import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial depth zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

The examples in `Tests/Example/Conjecture.scala` illustrate the rules in Scala. Scala checks
a primitive's function type. Here `PrimitiveSound` also requires the primitive to satisfy
its declared result type for every literal argument. Scala uses a selected type's upper
bound `upper` directly. Here `selUpper` yields `TLater upper`, and `skip` spends one evaluation
step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

/-- `Sub ctx source target` means that a value of type `source` can be used at type `target` in context `ctx`. -/
inductive Sub : {depth : Nat} → (ctx : Ctx) → (source : Typ depth) → (target : Typ depth) → Prop where
  | refl : Sub ctx typ typ
  | trans (left : Sub ctx source mid) (right : Sub ctx mid target) : Sub ctx source target

  | top : Sub ctx typ .TTop
  | bot : Sub ctx .TBot typ

  | andLeft : Sub ctx (.TAnd leftTyp rightTyp) leftTyp
  | andRight : Sub ctx (.TAnd leftTyp rightTyp) rightTyp
  | andIntro (left : Sub ctx source leftTyp) (right : Sub ctx source rightTyp) : Sub ctx source (.TAnd leftTyp rightTyp)

  | orLeft : Sub ctx leftTyp (.TOr leftTyp rightTyp)
  | orRight : Sub ctx rightTyp (.TOr leftTyp rightTyp)
  | orElim (left : Sub ctx leftTyp target) (right : Sub ctx rightTyp target) : Sub ctx (.TOr leftTyp rightTyp) target

  | member (lower : Sub ctx lower₂ lower₁) (upper : Sub ctx upper₁ upper₂) :
      Sub ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)
  | tighten {lower₁ lower₂ upper₁ upper₂ : Typ depth} :
      Sub ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
        (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

  | fn {output₁ output₂ : Binded depth .typ} (domain : Sub ctx input₂ input₁)
      (codomain : Sub (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only)) :
      Sub ctx (.TFn input₁ output₁) (.TFn input₂ output₂)

  | selLower (pathTyped : PureTyped ctx path (.TOnlyMember lower upper)) : Sub ctx lower (.TOnlySelection path)
  | selUpper (pathTyped : PureTyped ctx path (.TOnlyMember lower upper)) : Sub ctx (.TOnlySelection path) (.TLater upper)

/-- `PureTyped ctx path typ` reads a stable path's type. An ordinary function contributes only
its declared signature here, even as a call argument. `Typed.pure` checks the body.
`def keep(p: { type Type })(x: p.Type): p.Type = x` -/
inductive PureTyped : {depth : Nat} → (ctx : Ctx) → (path : Pure depth) → (typ : Typ depth) → Prop where
  | var (hasVar : ctx.HasVar path typ) : PureTyped ctx path typ
  | lit (repr : String) : PureTyped ctx (.val (.lit repr)) .TLit

  | fn : PureTyped ctx (.val (.fn input output body)) (.TFn input output)
  | fnPrimitive {op : (repr : String) → Val depth} (sound : PrimitiveSound ctx output op) :
      PureTyped ctx (.val (.fnPrimitive output op)) (.TFn .TLit output)

  | onlyTypeDef : PureTyped ctx (.val (.onlyTypeDef typ)) (.TOnlyMember typ typ)

  | sub (pathTyped : PureTyped ctx path source) (sub : Sub ctx source target) : PureTyped ctx path target

end

mutual

/-- `Call ctx callee arg result` assigns result type `result` to a call on a callee of type `callee` with argument `arg`.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Call : {depth : Nat} → (ctx : Ctx) → (callee : Typ depth) → (arg : Trm depth) → (result : Typ depth) → Prop where
  | pure (argTyped : Typed ctx (.pure path) input) (inst : Instantiates output path result) :
      Call ctx (.TFn input output) (.pure path) result
  | avoid {wide : Typ (depth + 1)} (argTyped : Typed ctx arg argTyp) (domain : Sub ctx argTyp input)
      (avoid : Sub (ctx.extend argTyp) (output.apply .only) wide) (fresh : Weakens result wide) :
      Call ctx (.TFn input output) arg result

  | sub (sub : Sub ctx source target) (call : Call ctx target arg result) : Call ctx source arg result

  | and (left : Call ctx callee₁ arg result₁) (right : Call ctx callee₂ arg result₂) :
      Call ctx (.TAnd callee₁ callee₂) arg (.TAnd result₁ result₂)
  | or (left : Call ctx callee₁ arg result₁) (right : Call ctx callee₂ arg result₂) :
      Call ctx (.TOr callee₁ callee₂) arg (.TOr result₁ result₂)

/-- `Typed ctx term typ` derives type `typ` for a term `term` in context `ctx`.
`val result: Int = ((x: Int) => x)(42)` -/
inductive Typed : {depth : Nat} → (ctx : Ctx) → (term : Trm depth) → (typ : Typ depth) → Prop where
  | pure (pathTyped : PureTyped ctx path typ)
      (check : ∀ {input output body} (_isFn : path = .val (.fn input output body)),
        Typed (ctx.extend input) (body.apply .only) (output.apply .only)) :
      Typed ctx (.pure path) typ
  | apply (fnTyped : Typed ctx fn callee) (call : Call ctx callee arg result) : Typed ctx (.apply fn arg) result

  | skip (termTyped : Typed ctx term (.TLater typ)) : Typed ctx (.skip term) typ
  | sub (termTyped : Typed ctx term source) (sub : Sub ctx source target) : Typed ctx term target

end

section
variable {depth} {ctx : Ctx}

theorem fundamental_subtyping {source target : Typ depth} (sub : Sub ctx source target) :
    SemSub ctx source target := by sorry

theorem fundamental_soundness {term : Trm depth} {typ : Typ depth} (typed : Typed ctx term typ) :
    SemTyped ctx term typ := by sorry

end

section
variable {term : Trm} {typ : Typ}

theorem systemD_diamond_soundness (typed : Typed .empty term typ) (fuel : Nat) :
    eval .empty term fuel ≠ .yield none := by sorry

theorem systemD_diamond_value_soundness {val} (typed : Typed .empty term typ) {fuel}
    (evals : eval .empty term fuel = .yield (some val)) (j : Nat) : semVal .empty typ j val := by sorry

end

end Lp2lc.Active.SysDDiamond
