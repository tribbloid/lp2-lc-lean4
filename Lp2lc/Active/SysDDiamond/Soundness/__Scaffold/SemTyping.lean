import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

namespace Lp2lc.Active.SysDDiamond

/-- Stable paths must resolve even at index zero, where `safe` alone is vacuous. -/
def SemPure {depth} (ctx : Ctx) (path : Pure depth) (typ : Typ depth) : Prop :=
  ∀ env j, semCtx depth ctx env j → ∃ val, evalPure env path = some val ∧ semVal env typ j val

/-- A call-site judgment shares the argument across all matching overloads. -/
def SemCall {depth} (ctx : Ctx) (callee : Typ depth) (arg : Trm depth) (result : Typ depth) : Prop :=
  ∀ env j, semCtx depth ctx env j → safe (λ j' argVal =>
    ∀ fnVal, semVal env callee j' fnVal → safe (semVal env result) (applyVal fnVal argVal) j') (eval env arg) j

section
variable {depth} {ctx : Ctx}
  {typ source target leftTyp rightTyp lower₁ lower₂ upper₁ upper₂ lowerTyp upperTyp input callee₁ callee₂ result result₁ result₂ : Typ depth}
  {output : Binded depth .typ} {path : Pure depth} {term arg : Trm depth}

theorem semSub_refl : SemSub ctx typ typ := by sorry

theorem semSub_trans {mid} (left : SemSub ctx source mid) (right : SemSub ctx mid target) :
    SemSub ctx source target := by sorry

theorem semSub_top : SemSub ctx typ .TTop := by sorry

theorem semSub_bot : SemSub ctx .TBot typ := by sorry

theorem semSub_and_left : SemSub ctx (.TAnd leftTyp rightTyp) leftTyp := by sorry

theorem semSub_and_right : SemSub ctx (.TAnd leftTyp rightTyp) rightTyp := by sorry

theorem semSub_and_intro (left : SemSub ctx source leftTyp) (right : SemSub ctx source rightTyp) :
    SemSub ctx source (.TAnd leftTyp rightTyp) := by sorry

theorem semSub_or_left : SemSub ctx leftTyp (.TOr leftTyp rightTyp) := by sorry

theorem semSub_or_right : SemSub ctx rightTyp (.TOr leftTyp rightTyp) := by sorry

theorem semSub_or_elim (left : SemSub ctx leftTyp target) (right : SemSub ctx rightTyp target) :
    SemSub ctx (.TOr leftTyp rightTyp) target := by sorry

theorem semSub_and_member_tighten :
    SemSub ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
      (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂)) := by sorry

theorem semSub_member (lower : SemSub ctx lower₂ lower₁) (upper : SemSub ctx upper₁ upper₂) :
    SemSub ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂) := by sorry

theorem semSub_fn {input₁ input₂} {output₁ output₂ : Binded depth .typ}
    (domain : SemSub ctx input₂ input₁)
    (codomain : SemSub (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only)) :
    SemSub ctx (.TFn input₁ output₁) (.TFn input₂ output₂) := by sorry

theorem compat_sel_lower (pathTyped : SemPure ctx path (.TOnlyMember lowerTyp upperTyp)) :
    SemSub ctx lowerTyp (.TOnlySelection path) := by sorry

theorem compat_sel_upper (pathTyped : SemPure ctx path (.TOnlyMember lowerTyp upperTyp)) :
    SemSub ctx (.TOnlySelection path) (.TLater upperTyp) := by sorry

theorem compat_sub (termTyped : SemTyped ctx term source) (sub : SemSub ctx source target) :
    SemTyped ctx term target := by sorry

theorem compat_var (hasVar : ctx.HasVar path typ) : SemPure ctx path typ := by sorry

theorem compat_pure_sub (pathTyped : SemPure ctx path source) (sub : SemSub ctx source target) :
    SemPure ctx path target := by sorry

theorem compat_pure (pathTyped : SemPure ctx path typ) : SemTyped ctx (.pure path) typ := by sorry

theorem compat_lit (repr : String) : SemPure (depth := depth) ctx (.val (.lit repr)) .TLit := by sorry

theorem compat_fn {body : Binded depth .trm}
    (bodyTyped : SemTyped (ctx.extend input) (body.apply .only) (output.apply .only)) :
    SemPure ctx (.val (.fn input output body)) (.TFn input output) := by sorry

theorem compat_fnPrimitive {op : String → Val depth} (sound : PrimitiveSound ctx output op) :
    SemPure ctx (.val (.fnPrimitive output op)) (.TFn .TLit output) := by sorry

theorem compat_onlyTypeDef : SemPure ctx (.val (.onlyTypeDef typ)) (.TOnlyMember typ typ) := by sorry

theorem compat_skip (termTyped : SemTyped ctx term (.TLater typ)) : SemTyped ctx (.skip term) typ := by sorry

theorem compat_apply (pathTyped : SemPure ctx path input) (inst : Instantiates output path result) :
    SemCall ctx (.TFn input output) (.pure path) result := by sorry

/-- Widen under the actual argument type, reversing the order in negative positions. -/
theorem compat_apply_avoid {wide : Typ (depth + 1)} {argTyp} (argTyped : SemTyped ctx arg argTyp)
    (domain : SemSub ctx argTyp input)
    (avoid : SemSub (ctx.extend argTyp) (output.apply .only) wide) (fresh : Weakens result wide) :
    SemCall ctx (.TFn input output) arg result := by sorry

/-- Project a single applicable intersection branch, including inside a union. -/
theorem compat_call_sub (sub : SemSub ctx source target) (call : SemCall ctx target arg result) :
    SemCall ctx source arg result := by sorry

theorem compat_apply_and (left : SemCall ctx callee₁ arg result₁) (right : SemCall ctx callee₂ arg result₂) :
    SemCall ctx (.TAnd callee₁ callee₂) arg (.TAnd result₁ result₂) := by sorry

theorem compat_apply_or (left : SemCall ctx callee₁ arg result₁) (right : SemCall ctx callee₂ arg result₂) :
    SemCall ctx (.TOr callee₁ callee₂) arg (.TOr result₁ result₂) := by sorry

theorem compat_call {fn callee} (fnTyped : SemTyped ctx fn callee)
    (call : SemCall ctx callee arg result) :
    SemTyped ctx (.apply fn arg) result := by sorry

end

section
variable {post : Nat → ExeVal → Prop} {run : Util.RecOpt ExeVal}

theorem safe_adequacy (safeRun : ∀ j, safe post run j) (fuel : Nat) : run fuel ≠ .yield none := by sorry

theorem safe_adequacy_val {val} (safeRun : ∀ j, safe post run j) {fuel}
    (evals : run fuel = .yield (some val)) (j : Nat) : post j val := by sorry

end

end Lp2lc.Active.SysDDiamond
