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

def semSub_refl : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial}, SemSub ctx typ typ

def semSub_trans : Prop :=
  ∀ {serial} {ctx : Ctx} {source : Typ serial} {mid target},
    SemSub ctx source mid → SemSub ctx mid target → SemSub ctx source target

def semSub_top : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial}, SemSub ctx typ .TTop

def semSub_bot : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial}, SemSub ctx .TBot typ

def semSub_and_left : Prop :=
  ∀ {serial} {ctx : Ctx} {leftTyp rightTyp : Typ serial}, SemSub ctx (.TAnd leftTyp rightTyp) leftTyp

def semSub_and_right : Prop :=
  ∀ {serial} {ctx : Ctx} {leftTyp rightTyp : Typ serial}, SemSub ctx (.TAnd leftTyp rightTyp) rightTyp

def semSub_and_intro : Prop :=
  ∀ {serial} {ctx : Ctx} {source : Typ serial} {leftTyp rightTyp},
    SemSub ctx source leftTyp → SemSub ctx source rightTyp → SemSub ctx source (.TAnd leftTyp rightTyp)

def semSub_or_left : Prop :=
  ∀ {serial} {ctx : Ctx} {leftTyp rightTyp : Typ serial}, SemSub ctx leftTyp (.TOr leftTyp rightTyp)

def semSub_or_right : Prop :=
  ∀ {serial} {ctx : Ctx} {leftTyp rightTyp : Typ serial}, SemSub ctx rightTyp (.TOr leftTyp rightTyp)

def semSub_or_elim : Prop :=
  ∀ {serial} {ctx : Ctx} {leftTyp rightTyp : Typ serial} {target},
    SemSub ctx leftTyp target → SemSub ctx rightTyp target → SemSub ctx (.TOr leftTyp rightTyp) target

def semSub_and_member_tighten : Prop :=
  ∀ {serial} {ctx : Ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    SemSub ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
      (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

def semSub_member : Prop :=
  ∀ {serial} {ctx : Ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    SemSub ctx lower₂ lower₁ → SemSub ctx upper₁ upper₂ →
      SemSub ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)

def semSub_fn : Prop :=
  ∀ {serial} {ctx : Ctx} {input₁ input₂} {output₁ output₂ : Binded serial .typ},
    SemSub ctx input₂ input₁ →
      SemSub (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only) →
      SemSub ctx (.TFn input₁ output₁) (.TFn input₂ output₂)

def compat_sel_lower : Prop :=
  ∀ {serial} {ctx : Ctx} {lowerTyp upperTyp : Typ serial} {path : Pure serial},
    SemPure ctx path (.TOnlyMember lowerTyp upperTyp) → SemSub ctx lowerTyp (.TOnlySelection path)

def compat_sel_upper : Prop :=
  ∀ {serial} {ctx : Ctx} {lowerTyp upperTyp : Typ serial} {path : Pure serial},
    SemPure ctx path (.TOnlyMember lowerTyp upperTyp) → SemSub ctx (.TOnlySelection path) (.TLater upperTyp)

def compat_sub : Prop :=
  ∀ {serial} {ctx : Ctx} {source : Typ serial} {target term},
    SemTyped ctx term source → SemSub ctx source target → SemTyped ctx term target

def compat_var : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial} {path}, ctx.HasVar path typ → SemPure ctx path typ

def compat_pure_sub : Prop :=
  ∀ {serial} {ctx : Ctx} {source : Typ serial} {target path},
    SemPure ctx path source → SemSub ctx source target → SemPure ctx path target

def compat_pure : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial} {path}, SemPure ctx path typ → SemTyped ctx (.pure path) typ

def compat_lit : Prop :=
  ∀ {serial} {ctx : Ctx} (repr : String), SemPure (serial := serial) ctx (.val (.lit repr)) .TLit

def compat_fn : Prop :=
  ∀ {serial} {ctx : Ctx} {input} {output : Binded serial .typ} {body : Binded serial .trm},
    SemTyped (ctx.extend input) (body.apply .only) (output.apply .only) →
      SemPure ctx (.val (.fn input output body)) (.TFn input output)

def compat_fnPrimitive : Prop :=
  ∀ {serial} {ctx : Ctx} {output : Binded serial .typ} {op},
    PrimitiveSound ctx output op → SemPure ctx (.val (.fnPrimitive output op)) (.TFn .TLit output)

def compat_onlyTypeDef : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial}, SemPure ctx (.val (.onlyTypeDef typ)) (.TOnlyMember typ typ)

def compat_skip : Prop :=
  ∀ {serial} {ctx : Ctx} {typ : Typ serial} {term}, SemTyped ctx term (.TLater typ) → SemTyped ctx (.skip term) typ

def compat_apply : Prop :=
  ∀ {serial} {ctx : Ctx} {input result} {output : Binded serial .typ} {path},
    SemPure ctx path input → Instantiates output path result → SemCall ctx (.TFn input output) (.pure path) result

/-- Widen under the actual argument type, reversing the order in negative positions. -/
def compat_apply_avoid : Prop :=
  ∀ {serial} {ctx : Ctx} {input argTyp result} {output : Binded serial .typ} {arg} {wide : Typ (serial + 1)},
    SemTyped ctx arg argTyp → SemSub ctx argTyp input →
      SemSub (ctx.extend argTyp) (output.apply .only) wide → Weakens result wide →
      SemCall ctx (.TFn input output) arg result

/-- Project a single applicable intersection branch, including inside a union. -/
def compat_call_sub : Prop :=
  ∀ {serial} {ctx : Ctx} {source : Typ serial} {target result arg},
    SemSub ctx source target → SemCall ctx target arg result → SemCall ctx source arg result

def compat_apply_and : Prop :=
  ∀ {serial} {ctx : Ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg : Trm serial},
    SemCall ctx callee₁ arg result₁ → SemCall ctx callee₂ arg result₂ →
      SemCall ctx (.TAnd callee₁ callee₂) arg (.TAnd result₁ result₂)

def compat_apply_or : Prop :=
  ∀ {serial} {ctx : Ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg : Trm serial},
    SemCall ctx callee₁ arg result₁ → SemCall ctx callee₂ arg result₂ →
      SemCall ctx (.TOr callee₁ callee₂) arg (.TOr result₁ result₂)

def compat_call : Prop :=
  ∀ {serial} {ctx : Ctx} {callee : Typ serial} {result fn arg},
    SemTyped ctx fn callee → SemCall ctx callee arg result → SemTyped ctx (.apply fn arg) result

def safe_adequacy : Prop :=
  ∀ {post : ExeVal → SiProp} {run : Util.RecOpt ExeVal}, (⊢ safe post run) → ∀ fuel : Nat, run fuel ≠ .yield none

def safe_adequacy_val : Prop :=
  ∀ {post : ExeVal → SiProp} {run : Util.RecOpt ExeVal} {val}, (⊢ safe post run) → ∀ {fuel},
    run fuel = .yield (some val) → ⊢ post val

end Lp2lc.Active.SysDDiamond
