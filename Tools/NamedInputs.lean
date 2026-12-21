import Lean

/-!
# `#named_inputs c`

Lists every hypothesis of theorem `c` whose type mentions a constant in namespace
`LimitsToLearning.Assumed`, and whether the hypothesis occurs in the proof term. Output lines,
parsed by the checker `scripts/check.py`:
`NAMED_INPUT <c> <binder> <used|UNUSED|NO-LAMBDA> [<const>,<const>]` and `NAMED_INPUTS_END <c>`.
Requires proof bodies to be visible: do not use the `module` header in project files.
-/

open Lean Elab Command

namespace Tools

/-- Leading `∀` binders of a type: name and binder type. -/
partial def forallBinders : Expr → Array (Name × Expr) → Array (Name × Expr)
  | .forallE n d b _, acc => forallBinders b (acc.push (n, d))
  | .mdata _ b, acc => forallBinders b acc
  | _, acc => acc

/-- Number of leading `fun` binders of a value, and the remaining body. -/
partial def lamBinders : Expr → Nat → Nat × Expr
  | .lam _ _ b _, k => lamBinders b (k + 1)
  | .mdata _ b, k => lamBinders b k
  | e, k => (k, e)

elab "#named_inputs " id:ident : command => do
  let c := id.getId
  let env ← getEnv
  let some ci := env.find? c | throwError "unknown constant {c}"
  let some v := ci.value? (allowOpaque := true) | throwError "{c} has no value"
  let pfx := `LimitsToLearning.Assumed
  let binders := forallBinders ci.type #[]
  let (k, body) := lamBinders v 0
  for i in [0:binders.size] do
    let (n, d) := binders[i]!
    let consts := d.getUsedConstants.filter (fun x => pfx.isPrefixOf x)
    unless consts.isEmpty do
      let flag :=
        if i < k then (if body.hasLooseBVar (k - 1 - i) then "used" else "UNUSED")
        else "NO-LAMBDA"
      let cs := ",".intercalate (consts.toList.map toString)
      logInfo m!"NAMED_INPUT {c} {n} {flag} [{cs}]"
  logInfo m!"NAMED_INPUTS_END {c}"

end Tools
