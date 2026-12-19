import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

/-- Stable paths must resolve even at index zero, where `safe` alone is vacuous. -/
def SemPure {serial} (ctx : Ctx) (path : Pure serial) (typ : Typ serial) : Prop :=
  ∀ env, semCtx serial ctx env ⊢ ∃ val, ⌜evalPure env path = some val⌝ ∧ semVal env typ val

/-- A call-site judgment shares the argument across all matching overloads. -/
def SemCall {serial} (ctx : Ctx) (callee : Typ serial) (arg : Trm serial) (result : Typ serial) : Prop :=
  ∀ env, semCtx serial ctx env ⊢ safe (λ argVal =>
    iprop(∀ fnVal, semVal env callee fnVal →
      safe (semVal env result) (applyVal fnVal argVal))) (eval env arg)

section
variable {serial} {ctx : Ctx}

theorem semSub_refl {typ : Typ serial} : SemSub ctx typ typ := by sorry

theorem semSub_trans {source : Typ serial} {mid target} (left : SemSub ctx source mid)
    (right : SemSub ctx mid target) : SemSub ctx source target := by sorry

section
variable {typ : Typ serial}

theorem semSub_top : SemSub ctx typ .TTop := by sorry

theorem semSub_bot : SemSub ctx .TBot typ := by sorry

end

section
variable {leftTyp rightTyp : Typ serial}

theorem semSub_and_left : SemSub ctx (.TAnd leftTyp rightTyp) leftTyp := by sorry

theorem semSub_and_right : SemSub ctx (.TAnd leftTyp rightTyp) rightTyp := by sorry

end

theorem semSub_and_intro {source : Typ serial} {leftTyp rightTyp} (left : SemSub ctx source leftTyp)
    (right : SemSub ctx source rightTyp) : SemSub ctx source (.TAnd leftTyp rightTyp) := by sorry

section
variable {leftTyp rightTyp : Typ serial}

theorem semSub_or_left : SemSub ctx leftTyp (.TOr leftTyp rightTyp) := by sorry

theorem semSub_or_right : SemSub ctx rightTyp (.TOr leftTyp rightTyp) := by sorry

theorem semSub_or_elim {target} (left : SemSub ctx leftTyp target) (right : SemSub ctx rightTyp target) :
    SemSub ctx (.TOr leftTyp rightTyp) target := by sorry

end

section
variable {lower₁ lower₂ upper₁ upper₂ : Typ serial}

theorem semSub_and_member_tighten :
    SemSub ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
      (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂)) := by sorry

theorem semSub_member (lower : SemSub ctx lower₂ lower₁) (upper : SemSub ctx upper₁ upper₂) :
    SemSub ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂) := by sorry

end

theorem semSub_fn {input₁ input₂} {output₁ output₂ : Binded serial .typ}
    (domain : SemSub ctx input₂ input₁)
    (codomain : SemSub (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only)) :
    SemSub ctx (.TFn input₁ output₁) (.TFn input₂ output₂) := by sorry

section
variable {lowerTyp upperTyp : Typ serial} {path : Pure serial}

theorem compat_sel_lower (pathTyped : SemPure ctx path (.TOnlyMember lowerTyp upperTyp)) :
    SemSub ctx lowerTyp (.TOnlySelection path) := by sorry

theorem compat_sel_upper (pathTyped : SemPure ctx path (.TOnlyMember lowerTyp upperTyp)) :
    SemSub ctx (.TOnlySelection path) (.TLater upperTyp) := by sorry

end

theorem compat_sub {source : Typ serial} {target term} (termTyped : SemTyped ctx term source)
    (sub : SemSub ctx source target) : SemTyped ctx term target := by sorry

theorem compat_var {typ : Typ serial} {path} (hasVar : ctx.HasVar path typ) :
    SemPure ctx path typ := by sorry

theorem compat_pure_sub {source : Typ serial} {target path} (pathTyped : SemPure ctx path source)
    (sub : SemSub ctx source target) : SemPure ctx path target := by sorry

theorem compat_pure {typ : Typ serial} {path} (pathTyped : SemPure ctx path typ) :
    SemTyped ctx (.pure path) typ := by sorry

theorem compat_lit (repr : String) : SemPure (serial := serial) ctx (.val (.lit repr)) .TLit := by sorry

theorem compat_fn {input} {output : Binded serial .typ} {body : Binded serial .trm}
    (bodyTyped : SemTyped (ctx.extend input) (body.apply .only) (output.apply .only)) :
    SemPure ctx (.val (.fn input output body)) (.TFn input output) := by sorry

theorem compat_fnPrimitive {output : Binded serial .typ} {op} (sound : PrimitiveSound ctx output op) :
    SemPure ctx (.val (.fnPrimitive output op)) (.TFn .TLit output) := by sorry

section
variable {typ : Typ serial}

theorem compat_onlyTypeDef : SemPure ctx (.val (.onlyTypeDef typ)) (.TOnlyMember typ typ) := by sorry

theorem compat_skip {term} (termTyped : SemTyped ctx term (.TLater typ)) :
    SemTyped ctx (.skip term) typ := by sorry

end

theorem compat_apply {input result} {output : Binded serial .typ} {path}
    (pathTyped : SemPure ctx path input) (inst : Instantiates output path result) :
    SemCall ctx (.TFn input output) (.pure path) result := by sorry

/-- Widen under the actual argument type, reversing the order in negative positions. -/
theorem compat_apply_avoid {input argTyp result} {output : Binded serial .typ} {arg} {wide : Typ (serial + 1)}
    (argTyped : SemTyped ctx arg argTyp) (domain : SemSub ctx argTyp input)
    (avoid : SemSub (ctx.extend argTyp) (output.apply .only) wide) (fresh : Weakens result wide) :
    SemCall ctx (.TFn input output) arg result := by sorry

/-- Project a single applicable intersection branch, including inside a union. -/
theorem compat_call_sub {source : Typ serial} {target result arg} (sub : SemSub ctx source target)
    (call : SemCall ctx target arg result) : SemCall ctx source arg result := by sorry

section
variable {result₁ result₂ callee₁ callee₂ : Typ serial} {arg : Trm serial}

theorem compat_apply_and (left : SemCall ctx callee₁ arg result₁) (right : SemCall ctx callee₂ arg result₂) :
    SemCall ctx (.TAnd callee₁ callee₂) arg (.TAnd result₁ result₂) := by sorry

theorem compat_apply_or (left : SemCall ctx callee₁ arg result₁) (right : SemCall ctx callee₂ arg result₂) :
    SemCall ctx (.TOr callee₁ callee₂) arg (.TOr result₁ result₂) := by sorry

end

theorem compat_call {callee : Typ serial} {result fn arg} (fnTyped : SemTyped ctx fn callee)
    (call : SemCall ctx callee arg result) : SemTyped ctx (.apply fn arg) result := by sorry

end

section
variable {post : ExeVal → SiProp} {run : Util.RecOpt ExeVal}

theorem safe_adequacy (safeRun : ⊢ safe post run) (fuel : Nat) : run fuel ≠ .yield none := by sorry

theorem safe_adequacy_val {val} (safeRun : ⊢ safe post run) {fuel}
    (evals : run fuel = .yield (some val)) (step : Nat) : (post val).holds step := by sorry

end

end Lp2lc.Active.SysDDiamond
