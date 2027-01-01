//! Signature help (parameter hints).

use crate::Analysis;
use fast_hash::FxHashSet;
use paths::WithPath;
use sml_statics_types::def;
use sml_statics_types::ty::{BoundTyVars, RecordData, Ty, TyData};
use sml_syntax::ast::{self, AstNode as _, SyntaxNodePtr};
use sml_syntax::kind::SyntaxToken;
use std::fmt::Write as _;
use std::ops::Range;
use text_pos::PositionUtf16;
use text_size_util::TextSize;

/// Signature help (parameter hints) for a function call.
#[derive(Debug, PartialEq, Eq)]
pub struct SignatureHelp {
  /// The label of the signature (e.g. `List.nth : 'a list * int -> 'a`).
  pub label: String,
  /// Markdown documentation for the callable, if any.
  pub documentation: Option<String>,
  /// Byte ranges into `label` for each parameter.
  pub parameters: Vec<Range<usize>>,
  /// The 0-based index into `parameters` of the active parameter, if any.
  pub active_parameter: Option<usize>,
}

pub(crate) fn get(analysis: &Analysis, pos: WithPath<PositionUtf16>) -> Option<SignatureHelp> {
  let file = analysis.source_files.get(&pos.path)?;
  let offset = file.syntax.pos_db.text_size_utf16(pos.val)?;
  let syntax = file.syntax.parse.root.syntax();
  if !syntax.text_range().contains_inclusive(offset) {
    return None;
  }
  if let Some(prev) = sml_syntax::prev_non_trivia_token(syntax, offset)
    && let Some(help) = from_prev_token(analysis, file, &prev, offset)
  {
    return Some(help);
  }
  // Fallback for multi-line curried calls where the cursor is right before an argument on a new
  // line (e.g. `List.foldl\n  f\n  |0`).
  if let Some(right) = sml_syntax::right_non_trivia_token(syntax, offset) {
    return from_right_token(analysis, file, &right, offset);
  }
  None
}

fn from_prev_token(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  prev: &sml_syntax::PrevToken,
  offset: TextSize,
) -> Option<SignatureHelp> {
  let mut cur = prev.token.parent()?;
  loop {
    if ast::Dec::can_cast(cur.kind()) {
      return None;
    }
    if let Some(app) = ast::AppExp::cast(cur.clone())
      && let Some(arg) = app.arg()
      && arg.syntax().text_range().contains_inclusive(prev.token.text_range().start())
      && let Some(active_arg) = active_arg_in_app_arg(&arg, offset)
      && let Some(help) = sig_help_for_app_arg(analysis, file, &app, &active_arg)
    {
      return Some(help);
    }
    if prev.has_space
      && !prev.has_newline
      && cur.text_range().end() <= offset
      && let Some(exp) = ast::Exp::cast(cur.clone())
      && can_be_app_func(&exp)
      && !is_app_arg(&cur)
      && let Some(help) = sig_help_for_next_arg(analysis, file, exp)
    {
      return Some(help);
    }
    cur = cur.parent()?;
  }
}

fn from_right_token(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  right: &SyntaxToken,
  offset: TextSize,
) -> Option<SignatureHelp> {
  let mut cur = right.parent()?;
  loop {
    if ast::Dec::can_cast(cur.kind()) {
      return None;
    }
    if let Some(app) = ast::AppExp::cast(cur.clone())
      && let Some(arg) = app.arg()
      && arg.syntax().text_range().contains_inclusive(right.text_range().start())
      && let Some(active_arg) = active_arg_in_app_arg(&arg, offset)
      && let Some(help) = sig_help_for_app_arg(analysis, file, &app, &active_arg)
    {
      return Some(help);
    }
    cur = cur.parent()?;
  }
}

fn can_be_app_func(exp: &ast::Exp) -> bool {
  matches!(
    exp,
    ast::Exp::AppExp(_)
      | ast::Exp::PathExp(_)
      | ast::Exp::ParenExp(_)
      | ast::Exp::SelectorExp(_)
      | ast::Exp::SeqExp(_)
      | ast::Exp::LetExp(_)
  )
}

fn is_app_arg(node: &sml_syntax::kind::SyntaxNode) -> bool {
  let Some(parent) = node.parent() else { return false };
  let Some(app) = ast::AppExp::cast(parent) else { return false };
  app.arg().is_some_and(|arg| arg.syntax().text_range() == node.text_range())
}

#[derive(Debug)]
enum ActiveArg {
  Whole,
  Tuple(usize),
  Record { cur_label: Option<String>, present_labels: FxHashSet<String> },
}

fn offset_in_delims(l: Option<SyntaxToken>, r: Option<SyntaxToken>, offset: TextSize) -> bool {
  let Some(l) = l else { return false };
  offset >= l.text_range().end() && r.is_none_or(|r| offset <= r.text_range().start())
}

fn active_arg_in_app_arg(arg: &ast::Exp, offset: TextSize) -> Option<ActiveArg> {
  match arg {
    ast::Exp::TupleExp(tuple) => {
      if !offset_in_delims(tuple.l_round(), tuple.r_round(), offset) {
        return None;
      }
      let idx = tuple
        .exp_args()
        .filter(|arg| arg.comma().is_some_and(|c| c.text_range().end() <= offset))
        .count();
      Some(ActiveArg::Tuple(idx))
    }
    ast::Exp::ParenExp(paren) => {
      if !offset_in_delims(paren.l_round(), paren.r_round(), offset) {
        return None;
      }
      if let Some(inner) = paren.exp()
        && matches!(inner, ast::Exp::TupleExp(_) | ast::Exp::RecordExp(_) | ast::Exp::ParenExp(_))
        && let Some(active) = active_arg_in_app_arg(&inner, offset)
      {
        return Some(active);
      }
      Some(ActiveArg::Tuple(0))
    }
    ast::Exp::RecordExp(record) => {
      if !offset_in_delims(record.l_curly(), record.r_curly(), offset) {
        return None;
      }
      let mut cur_label = None::<String>;
      let mut present_labels = FxHashSet::<String>::default();
      for row in record.exp_rows() {
        let lab_text = row.lab().map(|l| l.token.text().to_owned());
        if let Some(comma) = row.comma()
          && comma.text_range().end() <= offset
        {
          if let Some(lab) = lab_text {
            present_labels.insert(lab);
          }
          continue;
        }
        if row.syntax().text_range().start() <= offset && cur_label.is_none() {
          cur_label = lab_text;
        } else if let Some(lab) = lab_text {
          present_labels.insert(lab);
        }
      }
      Some(ActiveArg::Record { cur_label, present_labels })
    }
    ast::Exp::ListExp(list) => {
      offset_in_delims(list.l_square(), list.r_square(), offset).then_some(ActiveArg::Whole)
    }
    ast::Exp::VectorExp(vec) => {
      let list = vec.list_exp()?;
      offset_in_delims(list.l_square(), list.r_square(), offset).then_some(ActiveArg::Whole)
    }
    ast::Exp::SeqExp(seq) => {
      offset_in_delims(seq.l_round(), seq.r_round(), offset).then_some(ActiveArg::Whole)
    }
    _ => arg.syntax().text_range().contains_inclusive(offset).then_some(ActiveArg::Whole),
  }
}

fn unwrap_parens(mut exp: ast::Exp) -> ast::Exp {
  while let ast::Exp::ParenExp(ref paren) = exp {
    let Some(inner) = paren.exp() else { break };
    exp = inner;
  }
  exp
}

fn unwind_app(mut exp: ast::Exp) -> (ast::Exp, usize) {
  let mut applied = 0usize;
  loop {
    exp = unwrap_parens(exp);
    if let ast::Exp::AppExp(ref app) = exp
      && let Some(func) = app.func()
    {
      applied += 1;
      exp = func;
    } else {
      return (exp, applied);
    }
  }
}

fn sig_help_for_app_arg(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  app: &ast::AppExp,
  active_arg: &ActiveArg,
) -> Option<SignatureHelp> {
  let func = app.func()?;
  let (root_callee, curried_idx) = unwind_app(func);
  build_sig_help(analysis, file, &root_callee, curried_idx, active_arg)
}

fn sig_help_for_next_arg(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  exp: ast::Exp,
) -> Option<SignatureHelp> {
  let (root_callee, curried_idx) = unwind_app(exp);
  build_sig_help(analysis, file, &root_callee, curried_idx, &ActiveArg::Whole)
}

fn split_fn_ty(st: &sml_statics_types::St, mut ty: Ty) -> (Vec<Ty>, Ty) {
  let mut params = Vec::<Ty>::new();
  while let TyData::Fn(data) = st.tys.data(ty) {
    params.push(data.param);
    ty = data.res;
  }
  (params, ty)
}

fn is_tuple(rows: &RecordData) -> bool {
  rows.len() > 1 && rows.keys().enumerate().all(|(idx, lab)| sml_hir::Lab::tuple(idx) == *lab)
}

fn build_sig_help(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  root_callee: &ast::Exp,
  curried_idx: usize,
  active_arg: &ActiveArg,
) -> Option<SignatureHelp> {
  let ptr = SyntaxNodePtr::new(root_callee.syntax());
  let sml_hir::Idx::Exp(exp_idx) = file.syntax.lower.ptrs.ast_to_hir(&ptr)? else {
    return None;
  };
  let (inst_ty, ty_scheme) = file.info.get_exp_ty(exp_idx)?;
  // Prefer the polymorphic `TyScheme` so unsolved meta variables display as `'a` / `?a` rather
  // than `_`. Fall back to the instantiated `Ty` if `TyScheme` has fewer arrows than `curried_idx`
  // (e.g. `Fn.id (fn x => x + 1) |`).
  let from_scheme = ty_scheme.and_then(|ts| {
    let (params, res) = split_fn_ty(&analysis.syms_tys, ts.ty);
    (curried_idx < params.len()).then_some((params, res, Some(&ts.bound_vars)))
  });
  let (curried_params, res_ty, bound_vars) = if let Some(x) = from_scheme {
    x
  } else {
    let (params, res) = split_fn_ty(&analysis.syms_tys, inst_ty);
    if curried_idx >= params.len() {
      return None;
    }
    (params, res, None)
  };
  let defs = file.info.get_defs(exp_idx.into());
  let documentation = defs.and_then(|d| analysis.get_defs_doc(d));
  let callee_name = callee_path_name(root_callee);
  let param_names = extract_callee_param_names(analysis, file, root_callee, defs);
  Some(format_signature(
    &analysis.syms_tys,
    bound_vars,
    callee_name.as_deref(),
    &curried_params,
    res_ty,
    &param_names,
    curried_idx,
    active_arg,
    documentation,
  ))
}

fn callee_path_name(exp: &ast::Exp) -> Option<String> {
  let ast::Exp::PathExp(path_exp) = exp else { return None };
  let path = path_exp.path()?;
  let mut ret = String::new();
  for part in path.name_star_eq_dots() {
    if !ret.is_empty() {
      ret.push('.');
    }
    ret.push_str(part.name_star_eq()?.token.text());
  }
  (!ret.is_empty()).then_some(ret)
}

#[derive(Debug, Clone)]
enum ParamPat {
  None,
  Single(String),
  Tuple(Vec<Option<String>>),
}

impl ParamPat {
  fn merge(&mut self, other: Self) {
    match (self, other) {
      (this @ Self::None, other) => *this = other,
      (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
        for (x, y) in xs.iter_mut().zip(ys) {
          if x.is_none() {
            *x = y;
          }
        }
      }
      _ => {}
    }
  }
}

fn extract_callee_param_names(
  analysis: &Analysis,
  file: &mlb_statics::SourceFile,
  root_callee: &ast::Exp,
  defs: Option<&def::Set>,
) -> Vec<ParamPat> {
  if let ast::Exp::FnExp(fn_exp) = root_callee {
    let mut ret = Vec::new();
    extract_fn_exp_params(file, fn_exp, &mut ret);
    return ret;
  }
  let Some(defs) = defs else { return Vec::new() };
  for &def in defs {
    let Some(idx) = def.to_regular_idx() else { continue };
    let Some(def_file) = analysis.source_files.get(&idx.path) else { continue };
    let Some(ptr) = def_file.syntax.lower.ptrs.hir_to_ast(idx.val) else { continue };
    let root = def_file.syntax.parse.root.syntax();
    if let Some(fun_bind_ptr) = ptr.cast::<ast::FunBind>() {
      let fun_bind = fun_bind_ptr.to_node(root);
      let params = extract_fun_bind_params(def_file, &fun_bind);
      if !params.is_empty() {
        return params;
      }
    }
    let node = ptr.to_node(root);
    if let Some(val_bind) = find_simple_val_bind(&node)
      && let Some(rhs) = val_bind.eq_exp().and_then(|x| x.exp())
      && let Some(fn_exp) = unwrap_fn_exp(rhs)
    {
      let mut ret = Vec::new();
      extract_fn_exp_params(def_file, &fn_exp, &mut ret);
      if !ret.is_empty() {
        return ret;
      }
    }
  }
  Vec::new()
}

fn find_simple_val_bind(node: &sml_syntax::kind::SyntaxNode) -> Option<ast::ValBind> {
  let pat = ast::Pat::cast(node.clone())?;
  let mut cur = pat.syntax().clone();
  loop {
    let parent = cur.parent()?;
    if let Some(val_bind) = ast::ValBind::cast(parent.clone()) {
      return Some(val_bind);
    }
    if !matches!(
      parent.kind(),
      sml_syntax::kind::SyntaxKind::ParenPat | sml_syntax::kind::SyntaxKind::TypedPat
    ) {
      return None;
    }
    cur = parent;
  }
}

fn unwrap_fn_exp(mut exp: ast::Exp) -> Option<ast::FnExp> {
  loop {
    match exp {
      ast::Exp::FnExp(fn_exp) => return Some(fn_exp),
      ast::Exp::ParenExp(paren) => exp = paren.exp()?,
      ast::Exp::TypedExp(typed) => exp = typed.exp()?,
      _ => return None,
    }
  }
}

fn extract_fun_bind_params(
  def_file: &mlb_statics::SourceFile,
  fun_bind: &ast::FunBind,
) -> Vec<ParamPat> {
  let mut params = Vec::<ParamPat>::new();
  for case in fun_bind.fun_bind_cases() {
    let mut case_params = Vec::<ParamPat>::new();
    if let Some(ast::FunBindCaseHead::InfixFunBindCaseHead(head)) = case.fun_bind_case_head() {
      let lhs = head.lhs().and_then(|p| pat_var_name(def_file, &p));
      let rhs = head.rhs().and_then(|p| pat_var_name(def_file, &p));
      let tup = if lhs.is_some() || rhs.is_some() {
        ParamPat::Tuple(vec![lhs, rhs])
      } else {
        ParamPat::None
      };
      case_params.push(tup);
    }
    case_params.extend(case.pats().map(|p| extract_param_pat(def_file, &p)));
    if params.is_empty() {
      params = case_params;
    } else {
      for (dst, src) in params.iter_mut().zip(case_params) {
        dst.merge(src);
      }
    }
  }
  // If the first case's body is itself a `fn` expression, collect trailing curried params too.
  if let Some(body) =
    fun_bind.fun_bind_cases().next().and_then(|c| c.eq_exp()).and_then(|e| e.exp())
    && let Some(fn_exp) = unwrap_fn_exp(body)
  {
    extract_fn_exp_params(def_file, &fn_exp, &mut params);
  }
  params
}

fn extract_fn_exp_params(
  def_file: &mlb_statics::SourceFile,
  fn_exp: &ast::FnExp,
  ac: &mut Vec<ParamPat>,
) {
  let mut cur = ast::FnExp::cast(fn_exp.syntax().clone());
  while let Some(fe) = cur {
    let Some(matcher) = fe.matcher() else { break };
    let mut param = ParamPat::None;
    let mut first_body = None;
    for arm in matcher.arms() {
      if first_body.is_none() {
        first_body = arm.exp();
      }
      if let Some(pat) = arm.pat() {
        param.merge(extract_param_pat(def_file, &pat));
      }
    }
    ac.push(param);
    cur = first_body.and_then(unwrap_fn_exp);
  }
}

fn pat_var_name(def_file: &mlb_statics::SourceFile, pat: &ast::Pat) -> Option<String> {
  match pat {
    ast::Pat::ParenPat(p) => pat_var_name(def_file, &p.pat()?),
    ast::Pat::TypedPat(p) => pat_var_name(def_file, &p.pat()?),
    ast::Pat::AsPat(p) => pat_var_name(def_file, &p.pat()?),
    ast::Pat::ConPat(p) => {
      if p.pat().is_some() {
        return None;
      }
      let path = p.path()?;
      let mut parts = path.name_star_eq_dots();
      let fst = parts.next()?;
      if parts.next().is_some() {
        return None;
      }
      let ptr = SyntaxNodePtr::new(pat.syntax());
      if let Some(hir_idx) = def_file.syntax.lower.ptrs.ast_to_hir(&ptr)
        && def_file.info.get_defs(hir_idx).is_some()
      {
        return None;
      }
      Some(fst.name_star_eq()?.token.text().to_owned())
    }
    _ => None,
  }
}

fn extract_param_pat(def_file: &mlb_statics::SourceFile, pat: &ast::Pat) -> ParamPat {
  match pat {
    ast::Pat::ParenPat(p) => p.pat().map_or(ParamPat::None, |p| extract_param_pat(def_file, &p)),
    ast::Pat::TypedPat(p) => p.pat().map_or(ParamPat::None, |p| extract_param_pat(def_file, &p)),
    ast::Pat::AsPat(p) => {
      if let Some(tail) = p.as_pat_tail().and_then(|t| t.pat())
        && let inner @ ParamPat::Tuple(_) = extract_param_pat(def_file, &tail)
      {
        return inner;
      }
      pat_var_name(def_file, pat).map_or(ParamPat::None, ParamPat::Single)
    }
    ast::Pat::TuplePat(p) => {
      let elems: Vec<_> =
        p.pat_args().map(|arg| arg.pat().and_then(|pat| pat_var_name(def_file, &pat))).collect();
      if elems.len() > 1 && elems.iter().any(Option::is_some) {
        ParamPat::Tuple(elems)
      } else {
        ParamPat::None
      }
    }
    _ => pat_var_name(def_file, pat).map_or(ParamPat::None, ParamPat::Single),
  }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn format_signature(
  st: &sml_statics_types::St,
  bound_vars: Option<&BoundTyVars>,
  callee_name: Option<&str>,
  curried_params: &[Ty],
  res_ty: Ty,
  param_names: &[ParamPat],
  active_curried_idx: usize,
  active_arg: &ActiveArg,
  documentation: Option<String>,
) -> SignatureHelp {
  let mut label = String::new();
  if let Some(name) = callee_name {
    label.push_str(name);
    label.push_str(" : ");
  }
  let mut parameters = Vec::<Range<usize>>::new();
  let mut active_parameter = None::<usize>;

  for (idx, &param_ty) in curried_params.iter().enumerate() {
    if idx > 0 {
      label.push_str(" -> ");
    }
    let param_pat = param_names.get(idx);
    let is_active = idx == active_curried_idx;

    match st.tys.data(param_ty) {
      TyData::Record(rows) if is_tuple(&rows) => {
        let split_elems = is_active && matches!(active_arg, ActiveArg::Tuple(_));
        let elem_names = match param_pat {
          Some(ParamPat::Tuple(names)) if names.len() == rows.len() => Some(names.as_slice()),
          _ => None,
        };
        let whole_name = match param_pat {
          Some(ParamPat::Single(name)) => Some(name.as_str()),
          _ => None,
        };
        let whole_start = if let Some(name) = whole_name {
          label.push('(');
          let start = label.len();
          label.push_str(name);
          label.push_str(" : ");
          start
        } else {
          label.len()
        };
        let base_param_idx = parameters.len();
        for (elem_idx, &elem_ty) in rows.values().enumerate() {
          if elem_idx > 0 {
            label.push_str(" * ");
          }
          let elem_name = elem_names.and_then(|ns| ns[elem_idx].as_deref());
          let elem_range = write_tuple_elem(&mut label, st, bound_vars, elem_ty, elem_name);
          if split_elems {
            parameters.push(elem_range);
          }
        }
        let whole_end = label.len();
        if whole_name.is_some() {
          label.push(')');
        }
        if split_elems {
          if let ActiveArg::Tuple(tuple_idx) = *active_arg
            && tuple_idx < rows.len()
          {
            active_parameter = Some(base_param_idx + tuple_idx);
          }
        } else {
          if is_active {
            active_parameter = Some(parameters.len());
          }
          parameters.push(whole_start..whole_end);
        }
      }
      TyData::Record(rows) if !rows.is_empty() => {
        let split_fields = is_active && matches!(active_arg, ActiveArg::Record { .. });
        let whole_start = label.len();
        label.push_str("{ ");
        let base_param_idx = parameters.len();
        let mut field_labs = Vec::<String>::with_capacity(rows.len());
        for (field_idx, (lab, &field_ty)) in rows.iter().enumerate() {
          if field_idx > 0 {
            label.push_str(", ");
          }
          let field_start = label.len();
          let lab_str = lab.to_string();
          label.push_str(&lab_str);
          label.push_str(" : ");
          write_ty(&mut label, st, bound_vars, field_ty);
          let field_end = label.len();
          if split_fields {
            parameters.push(field_start..field_end);
            field_labs.push(lab_str);
          }
        }
        label.push_str(" }");
        let whole_end = label.len();
        if split_fields {
          if let ActiveArg::Record { cur_label, present_labels } = active_arg {
            let field_idx = find_record_field(&field_labs, cur_label.as_deref(), present_labels);
            active_parameter = Some(base_param_idx + field_idx);
          }
        } else {
          if is_active {
            active_parameter = Some(parameters.len());
          }
          parameters.push(whole_start..whole_end);
        }
      }
      _ => {
        let name = match param_pat {
          Some(ParamPat::Single(name)) => Some(name.as_str()),
          _ => None,
        };
        let range = write_curried_param(&mut label, st, bound_vars, param_ty, name);
        if is_active {
          active_parameter = Some(parameters.len());
        }
        parameters.push(range);
      }
    }
  }

  label.push_str(" -> ");
  write_ty(&mut label, st, bound_vars, res_ty);

  SignatureHelp { label, documentation, parameters, active_parameter }
}

fn find_record_field(
  field_labs: &[String],
  cur_label: Option<&str>,
  present_labels: &FxHashSet<String>,
) -> usize {
  if let Some(cur) = cur_label {
    if let Some(idx) = field_labs.iter().position(|lab| lab == cur) {
      return idx;
    }
    if let Some(idx) = field_labs.iter().position(|lab| lab.starts_with(cur)) {
      return idx;
    }
  }
  field_labs.iter().position(|lab| !present_labels.contains(lab)).unwrap_or(0)
}

fn write_curried_param(
  buf: &mut String,
  st: &sml_statics_types::St,
  bound_vars: Option<&BoundTyVars>,
  ty: Ty,
  name: Option<&str>,
) -> Range<usize> {
  if let Some(name) = name {
    buf.push('(');
    let start = buf.len();
    buf.push_str(name);
    buf.push_str(" : ");
    write_ty(buf, st, bound_vars, ty);
    let end = buf.len();
    buf.push(')');
    start..end
  } else {
    let start = buf.len();
    let needs_parens = matches!(st.tys.data(ty), TyData::Fn(_));
    if needs_parens {
      buf.push('(');
    }
    write_ty(buf, st, bound_vars, ty);
    if needs_parens {
      buf.push(')');
    }
    start..buf.len()
  }
}

fn write_tuple_elem(
  buf: &mut String,
  st: &sml_statics_types::St,
  bound_vars: Option<&BoundTyVars>,
  ty: Ty,
  name: Option<&str>,
) -> Range<usize> {
  if let Some(name) = name {
    buf.push('(');
    let start = buf.len();
    buf.push_str(name);
    buf.push_str(" : ");
    write_ty(buf, st, bound_vars, ty);
    let end = buf.len();
    buf.push(')');
    start..end
  } else {
    let start = buf.len();
    let needs_parens = match st.tys.data(ty) {
      TyData::Fn(_) => true,
      TyData::Record(rows) => is_tuple(&rows),
      _ => false,
    };
    if needs_parens {
      buf.push('(');
    }
    write_ty(buf, st, bound_vars, ty);
    if needs_parens {
      buf.push(')');
    }
    start..buf.len()
  }
}

fn write_ty(
  buf: &mut String,
  st: &sml_statics_types::St,
  bound_vars: Option<&BoundTyVars>,
  ty: Ty,
) {
  let _ =
    write!(buf, "{}", ty.display_with_bound_vars(bound_vars, st, config::DiagnosticLines::One));
}
