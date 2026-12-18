import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial depth zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

The examples in `Tests/Example/Conjecture.scala` illustrate the rules in Scala. Scala checks
a primitive's function type. Here `PrimitiveSound` also requires the primitive to satisfy
its declared result type for every literal argument. Scala uses a selected type's upper
bound `U` directly. Here `selUpper` yields `TLater U`, and `skip` spends one evaluation
step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

namespace Pre

/- Pass the judgments defined later as parameters. `Typed` ties them together below.
Keep depth and context as indices so nested derivations can extend both under a binder. -/
set_option inductive.autoPromoteIndices false

section

variable (PureTyped : {n : Nat} → (Γ : Ctx) → (p : Pure n) → (T : Typ n) → Prop)

/- following rules are explained in the companion "Conjecture.scala" -/

/-- `Sub Γ S T` means that a value of type `S` can be used at type `T` in context `Γ`.-/
inductive Sub : {n : Nat} → (Γ : Ctx) → (source : Typ n) → (target : Typ n) → Prop where
  | refl : Sub Γ T T
  | trans (left : Sub Γ S T) (right : Sub Γ T U) : Sub Γ S U

  | top : Sub Γ T .TTop
  | bot : Sub Γ .TBot T

  | andLeft : Sub Γ (.TAnd S T) S
  | andRight : Sub Γ (.TAnd S T) T
  | andIntro (left : Sub Γ S T) (right : Sub Γ S U) : Sub Γ S (.TAnd T U)

  | orLeft : Sub Γ S (.TOr S T)
  | orRight : Sub Γ T (.TOr S T)
  | orElim (left : Sub Γ S U) (right : Sub Γ T U) : Sub Γ (.TOr S T) U

  | member (lo : Sub Γ T S) (hi : Sub Γ A B) : Sub Γ (.TOnlyMember S A) (.TOnlyMember T B)
  | tighten {L₁ L₂ U₁ U₂ : Typ n} :
      Sub Γ (.TAnd (.TOnlyMember L₁ U₁) (.TOnlyMember L₂ U₂)) (.TOnlyMember (.TOr L₁ L₂) (.TAnd U₁ U₂))

/-
 TODO: rename:
 S -> S1, T -> S2,
 D -> D1, other -> D2
-/
  | fn {other : SysDDiamond.Binder n .typ} (domain : Sub Γ T S)
      (codomain : Sub (Γ.extend T) (D.apply .only) (other.apply .only)) :
      Sub Γ (.TFn S D) (.TFn T other)

  | selLower (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ S (.TOnlySelection p)
  | selUpper (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ (.TOnlySelection p) (.TLater U)

end

variable (Typed : {n : Nat} → (Γ : Ctx) → (e : Trm n) → (T : Typ n) → Prop)

/-- `PureTyped Γ p T` types a stable expression `p` that can also occur in a type selection.
`def keep(p: { type Type })(x: p.Type): p.Type = x` -/
inductive PureTyped : {n : Nat} → (Γ : Ctx) → (path : Pure n) → (typ : Typ n) → Prop where
  | var (h : Γ.HasVar p T) : PureTyped Γ p T
  | lit (b : String) : PureTyped Γ (.val (.lit b)) .TLit

  | fn {body : SysDDiamond.Binder n .trm}
      (h : Typed (Γ.extend S) (body.apply .only) (D.apply .only)) :
      PureTyped Γ (.val (.fn S D body)) (.TFn S D)
  | fnPrimitive {op : (repr : String) → Val n} (h : PrimitiveSound Γ D op) :
      PureTyped Γ (.val (.fnPrimitive D op)) (.TFn .TLit D)

  | onlyTypeDef : PureTyped Γ (.val (.onlyTypeDef T)) (.TOnlyMember T T)

  | sub (h : PureTyped Γ p S) (sub : Sub @PureTyped Γ S T) : PureTyped Γ p T

/-- `Call Γ F a R` assigns result type `R` to a call on a callee of type `F` with argument `a`.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Call : {n : Nat} → (Γ : Ctx) → (callee : Typ n) → (arg : Trm n) → (result : Typ n) → Prop where
  | pure (arg : PureTyped @Typed Γ p S) (inst : Instantiates D p R) : Call Γ (.TFn S D) (.pure p) R
  | avoid {wide : Typ (n + 1)} (arg : Typed Γ a A) (domain : Sub (@PureTyped @Typed) Γ A S)
      (avoid : Sub (@PureTyped @Typed) (Γ.extend A) (D.apply .only) wide) (fresh : Weakens R wide) :
      Call Γ (.TFn S D) a R

  | sub (sub : Sub (@PureTyped @Typed) Γ F G) (call : Call Γ G a R) : Call Γ F a R

  | and (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TAnd F G) a (.TAnd S T)
  | or (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TOr F G) a (.TOr S T)

end Pre

/-- `Typed Γ e T` derives type `T` for a term `e` in context `Γ`.
`val result: Int = ((x: Int) => x)(42)` -/
inductive Typed : {n : Nat} → (Γ : Ctx) → (term : Trm n) → (typ : Typ n) → Prop where
  | pure (h : Pre.PureTyped @Typed Γ p T) : Typed Γ (.pure p) T
  | apply (fn : Typed Γ e F) (call : Pre.Call @Typed Γ F a R) : Typed Γ (.apply e a) R

  | skip (h : Typed Γ e (.TLater T)) : Typed Γ (.skip e) T
  | sub (h : Typed Γ e S) (sub : Pre.Sub (@Pre.PureTyped @Typed) Γ S T) : Typed Γ e T

-- Specialize all three rule families to the same term typing judgment.
abbrev PureTyped := @Pre.PureTyped @Typed
abbrev Sub := @Pre.Sub @PureTyped
abbrev Call := @Pre.Call @Typed

variable {n : Nat} {Γ : Ctx} {S T : Typ n} {e : Trm n}

theorem fundamental_subtyping (h : Sub Γ S T) : SemSub Γ S T := by sorry

theorem fundamental_soundness (ht : Typed Γ e T) : SemTyped Γ e T := by sorry

variable {e : Trm} {T : Typ}

theorem systemD_diamond_soundness (ht : Typed .empty e T) (fuel : Nat) :
    eval .empty e fuel ≠ .yield none := by sorry

theorem systemD_diamond_value_soundness {v : ExeVal} (ht : Typed .empty e T) {fuel : Nat}
    (hok : eval .empty e fuel = .yield (some v)) (j : Nat) : (semVal .empty T v).holds j := by sorry

end Lp2lc.Active.SysDDiamond
