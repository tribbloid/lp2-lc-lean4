import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial depth zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions. A primitive must satisfy its
declared output for every literal argument. Selection guards the stored type for one step,
so the upper bound is delayed and a term can consume that delay with `skip`.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

/-- `Sub Γ S T` means that a value of type `S` can be used at type `T` in context `Γ`. -/
inductive Sub : {n : Nat} → (Γ : Ctx) → (source : Typ n) → (target : Typ n) → Prop where
  /-- Every type is a subtype of itself. -/
  | refl : Sub Γ T T
  /-- Chain two subtyping derivations through the intermediate type `T`. -/
  | trans (left : Sub Γ S T) (right : Sub Γ T U) : Sub Γ S U
  /-- Every type is a subtype of the top type. -/
  | top : Sub Γ T .TTop
  /-- The bottom type is a subtype of every type. -/
  | bot : Sub Γ .TBot T
  /-- Project the left component of `S & T`. -/
  | andLeft : Sub Γ (.TAnd S T) S
  /-- Project the right component of `S & T`. -/
  | andRight : Sub Γ (.TAnd S T) T
  /-- A common subtype of `T` and `U` is a subtype of their intersection. -/
  | andIntro (left : Sub Γ S T) (right : Sub Γ S U) : Sub Γ S (.TAnd T U)
  /-- Inject the left alternative into `S | T`. -/
  | orLeft : Sub Γ S (.TOr S T)
  /-- Inject the right alternative into `S | T`. -/
  | orRight : Sub Γ T (.TOr S T)
  /-- A common supertype of `S` and `T` is a supertype of their union. -/
  | orElim (left : Sub Γ S U) (right : Sub Γ T U) : Sub Γ (.TOr S T) U
  /-- Widen a member declaration by lowering its lower bound and raising its upper bound. -/
  | member (lo : Sub Γ T S) (hi : Sub Γ A B) : Sub Γ (.TOnlyMember S A) (.TOnlyMember T B)
  /-- Combine bounds on the same member by joining the lower bounds and meeting the upper bounds. -/
  | tighten {L₁ L₂ U₁ U₂ : Typ n} : Sub Γ (.TAnd (.TOnlyMember L₁ U₁) (.TOnlyMember L₂ U₂))
      (.TOnlyMember (.TOr L₁ L₂) (.TAnd U₁ U₂))
  /-- Compare inputs contravariantly, then compare dependent outputs under the target input type. -/
  | fn {other : Binder n .typ} (domain : Sub Γ T S)
      (codomain : Sub (Γ.extend T) (D.apply .only) (other.apply .only)) :
      Sub Γ (.TFn S D) (.TFn T other)
  /-- Use the declared lower bound `S` as a subtype of `p.Type`. -/
  | selLower (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ S (.TOnlySelection p)
  /-- Expose the upper bound `U` of `p.Type` after one logical step. -/
  | selUpper (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ (.TOnlySelection p) (.TLater U)

/-- `PureTyped Γ p T` types a stable expression `p` that can also occur in a type selection. -/
inductive PureTyped : {n : Nat} → (Γ : Ctx) → (path : Pure n) → (typ : Typ n) → Prop where
  /-- Look up a reference and weaken its stored annotation to the current scope. -/
  | var (h : Γ.HasVar p T) : PureTyped Γ p T
  /-- Assign the literal type to a literal with payload `b`. -/
  | lit (b : String) : PureTyped Γ (.val (.lit b)) .TLit
  /-- Check the body against the dependent result type with the parameter bound at `S`. -/
  | fn {body : Binder n .trm} (h : Typed (Γ.extend S) (body.apply .only) (D.apply .only)) :
      PureTyped Γ (.val (.fn S body)) (.TFn S D)
  /-- Require the primitive to satisfy its declared result type for every literal input. -/
  | fnPrimitive {op : (repr : String) → Val n} (h : PrimitiveSound Γ D op) :
      PureTyped Γ (.val (.fnPrimitive D op)) (.TFn .TLit D)
  /-- Give `new { type Type = T }` the exact member bounds `T` and `T`. -/
  | onlyTypeDef : PureTyped Γ (.val (.onlyTypeDef T)) (.TOnlyMember T T)
  /-- Widen the type of `p` while preserving its use as a stable path. -/
  | sub (h : PureTyped Γ p S) (sub : Sub Γ S T) : PureTyped Γ p T

/-- `Call Γ F a R` assigns result type `R` to a call on a callee of type `F` with argument `a`. -/
inductive Call : {n : Nat} → (Γ : Ctx) → (callee : Typ n) → (arg : Trm n) → (result : Typ n) → Prop where
  /-- Instantiate the dependent result type with the stable argument `p`. -/
  | pure (arg : PureTyped Γ p S) (inst : Instantiates D p R) : Call Γ (.TFn S D) (.pure p) R
  /-- Widen the result under the argument type `A` to a type `R` expressible outside the binder. -/
  | avoid {wide : Typ (n + 1)} (arg : Typed Γ a A) (domain : Sub Γ A S)
      (avoid : Sub (Γ.extend A) (D.apply .only) wide) (fresh : Weakens R wide) :
      Call Γ (.TFn S D) a R
  /-- Call through a supertype of `F`, for example to select one applicable intersection branch. -/
  | sub (sub : Sub Γ F G) (call : Call Γ G a R) : Call Γ F a R
  /-- Intersect the results when both components accept the same argument. -/
  | and (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TAnd F G) a (.TAnd S T)
  /-- Require both alternatives to accept the argument and take the union of their results. -/
  | or (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TOr F G) a (.TOr S T)

/-- `Typed Γ e T` derives type `T` for a term `e` in context `Γ`. -/
inductive Typed : {n : Nat} → (Γ : Ctx) → (term : Trm n) → (typ : Typ n) → Prop where
  /-- Use a stable expression as a term of the same type. -/
  | pure (h : PureTyped Γ p T) : Typed Γ (.pure p) T
  /-- Type the callee, then use `Call` to determine the result for this argument. -/
  | apply (fn : Typed Γ e F) (call : Call Γ F a R) : Typed Γ (.apply e a) R
  /-- Spend one evaluation step to remove one `TLater` guard from the result type. -/
  | skip (h : Typed Γ e (.TLater T)) : Typed Γ (.skip e) T
  /-- Use a term of type `S` at any supertype `T`. -/
  | sub (h : Typed Γ e S) (sub : Sub Γ S T) : Typed Γ e T

end

variable {n : Nat} {Γ : Ctx} {S T : Typ n} {e : Trm n}

theorem fundamental_subtyping (h : Sub Γ S T) : SemSub Γ S T := by sorry

theorem fundamental_soundness (ht : Typed Γ e T) : SemTyped Γ e T := by sorry

variable {e : Trm} {T : Typ}

theorem systemD_diamond_soundness (ht : Typed .empty e T) (fuel : Nat) :
    eval .empty e fuel ≠ .yield none := by sorry

theorem systemD_diamond_value_soundness {v : ExeVal} (ht : Typed .empty e T) {fuel : Nat}
    (hok : eval .empty e fuel = .yield (some v)) (j : Nat) : (semVal .empty T v).holds j := by sorry

end Lp2lc.Active.SysDDiamond
