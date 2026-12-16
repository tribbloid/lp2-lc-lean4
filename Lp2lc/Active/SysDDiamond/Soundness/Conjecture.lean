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

/-- `Sub Γ S T` means that a value of type `S` can be used at type `T` in context `Γ`.
Scala's `summon` asks the compiler for evidence of subtyping.
`def evidence[T, S <: T] = summon[S <:< T]` -/
inductive Sub : {n : Nat} → (Γ : Ctx) → (source : Typ n) → (target : Typ n) → Prop where
  /-- Every type is a subtype of itself.
  `def refl[T] = summon[T <:< T]` -/
  | refl : Sub Γ T T
  /-- Chain two subtyping derivations through the intermediate type `T`.
  `def trans[U, T <: U, S <: T] = summon[S <:< U]` -/
  | trans (left : Sub Γ S T) (right : Sub Γ T U) : Sub Γ S U
  /-- Every type is a subtype of the top type.
  `def top[T] = summon[T <:< Any]` -/
  | top : Sub Γ T .TTop
  /-- The bottom type is a subtype of every type.
  `def bottom[T] = summon[Nothing <:< T]` -/
  | bot : Sub Γ .TBot T
  /-- Project the left component of `S & T`.
  `def left[S, T] = summon[(S & T) <:< S]` -/
  | andLeft : Sub Γ (.TAnd S T) S
  /-- Project the right component of `S & T`.
  `def right[S, T] = summon[(S & T) <:< T]` -/
  | andRight : Sub Γ (.TAnd S T) T
  /-- A common subtype of `T` and `U` is a subtype of their intersection.
  `def meet[S, T >: S, U >: S] = summon[S <:< (T & U)]` -/
  | andIntro (left : Sub Γ S T) (right : Sub Γ S U) : Sub Γ S (.TAnd T U)
  /-- Inject the left alternative into `S | T`.
  `def inLeft[S, T] = summon[S <:< (S | T)]` -/
  | orLeft : Sub Γ S (.TOr S T)
  /-- Inject the right alternative into `S | T`.
  `def inRight[S, T] = summon[T <:< (S | T)]` -/
  | orRight : Sub Γ T (.TOr S T)
  /-- A common supertype of `S` and `T` is a supertype of their union.
  `def join[U, S <: U, T <: U] = summon[(S | T) <:< U]` -/
  | orElim (left : Sub Γ S U) (right : Sub Γ T U) : Sub Γ (.TOr S T) U
  /-- Widen a member declaration by lowering its lower bound and raising its upper bound.

  ```scala
  def widen[T, S >: T, A >: S, B >: A](x: { type Type >: S <: A }):
      { type Type >: T <: B } = x
  ```
  -/
  | member (lo : Sub Γ T S) (hi : Sub Γ A B) : Sub Γ (.TOnlyMember S A) (.TOnlyMember T B)
  /-- Combine bounds on the same member by joining the lower bounds and meeting the upper bounds.

  ```scala
  def combine[L1, L2, U1 >: L1 | L2, U2 >: L1 | L2](
      x: { type Type >: L1 <: U1 } & { type Type >: L2 <: U2 }
  ): { type Type >: L1 | L2 <: U1 & U2 } = x
  ```
  -/
  | tighten {L₁ L₂ U₁ U₂ : Typ n} : Sub Γ (.TAnd (.TOnlyMember L₁ U₁) (.TOnlyMember L₂ U₂))
      (.TOnlyMember (.TOr L₁ L₂) (.TAnd U₁ U₂))
  /-- Compare inputs contravariantly, then compare dependent outputs under the target input type.

  ```scala
  def specialize(f: (p: { type Type }) => p.Type & String):
      { type Type >: String } => String = f
  ```
  -/
  | fn {other : Binder n .typ} (domain : Sub Γ T S)
      (codomain : Sub (Γ.extend T) (D.apply .only) (other.apply .only)) :
      Sub Γ (.TFn S D) (.TFn T other)
  /-- Use the declared lower bound `S` as a subtype of `p.Type`.
  `def lower[S](p: { type Type >: S }) = summon[S <:< p.Type]` -/
  | selLower (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ S (.TOnlySelection p)
  /-- Expose the upper bound `U` of `p.Type` after one logical step.
  Scala checks the upper bound directly. The Lean rule concludes `TLater U`.
  `def upper[U](p: { type Type <: U }) = summon[p.Type <:< U]` -/
  | selUpper (h : PureTyped Γ p (.TOnlyMember S U)) : Sub Γ (.TOnlySelection p) (.TLater U)

/-- `PureTyped Γ p T` types a stable expression `p` that can also occur in a type selection.
`def keep(p: { type Type })(x: p.Type): p.Type = x` -/
inductive PureTyped : {n : Nat} → (Γ : Ctx) → (path : Pure n) → (typ : Typ n) → Prop where
  /-- Look up a reference and weaken its stored annotation to the current scope.
  `def capture[T](x: T): Int => T = i => x` -/
  | var (h : Γ.HasVar p T) : PureTyped Γ p T
  /-- Assign the literal type to a literal with payload `b`.
  `val greeting: String = "hello"` -/
  | lit (b : String) : PureTyped Γ (.val (.lit b)) .TLit
  /-- Check the body against the dependent result type with the parameter bound at `S`.
  `val id: (p: { type Type }) => p.Type => p.Type = p => x => x` -/
  | fn {body : Binder n .trm} (h : Typed (Γ.extend S) (body.apply .only) (D.apply .only)) :
      PureTyped Γ (.val (.fn S body)) (.TFn S D)
  /-- Require the primitive to satisfy its declared result type for every literal input.
  Scala checks the function type. Lean also requires a semantic guarantee via `PrimitiveSound`.
  `val negate: Boolean => Boolean = b => !b` -/
  | fnPrimitive {op : (repr : String) → Val n} (h : PrimitiveSound Γ D op) :
      PureTyped Γ (.val (.fnPrimitive D op)) (.TFn .TLit D)
  /-- Give `new { type Type = T }` the exact member bounds `T` and `T`.
  `val text: { type Type = String } = new { type Type = String }` -/
  | onlyTypeDef : PureTyped Γ (.val (.onlyTypeDef T)) (.TOnlyMember T T)
  /-- Widen the type of `p` while preserving its use as a stable path.

  ```scala
  val p: { type Type <: CharSequence } = new { type Type = String }
  def retain(x: p.Type): p.Type = x
  ```
  -/
  | sub (h : PureTyped Γ p S) (sub : Sub Γ S T) : PureTyped Γ p T

/-- `Call Γ F a R` assigns result type `R` to a call on a callee of type `F` with argument `a`.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Call : {n : Nat} → (Γ : Ctx) → (callee : Typ n) → (arg : Trm n) → (result : Typ n) → Prop where
  /-- Instantiate the dependent result type with the stable argument `p`.
  `def read(p: { type Type }, f: (x: { type Type }) => x.Type): p.Type = f(p)` -/
  | pure (arg : PureTyped Γ p S) (inst : Instantiates D p R) : Call Γ (.TFn S D) (.pure p) R
  /-- Widen the result under the argument type `A` to a type `R` expressible outside the binder.
  Here `x.Type` occurs as an input, so the result uses the lower bound `String`.

  ```scala
  def avoid(make: () => { type Type >: String }, f: (x: { type Type }) => x.Type => Int):
      String => Int = f(make())
  ```
  -/
  | avoid {wide : Typ (n + 1)} (arg : Typed Γ a A) (domain : Sub Γ A S)
      (avoid : Sub (Γ.extend A) (D.apply .only) wide) (fresh : Weakens R wide) :
      Call Γ (.TFn S D) a R
  /-- Call through a supertype of `F`, for example to select one applicable intersection branch.
  `def select(f: (String => Int) & (Boolean => String)): Int = f("abc")` -/
  | sub (sub : Sub Γ F G) (call : Call Γ G a R) : Call Γ F a R
  /-- Intersect the results when both components accept the same argument.
  `def both[A, B, S, T](f: (A => S) & (B => T), a: A & B): S & T = f(a)` -/
  | and (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TAnd F G) a (.TAnd S T)
  /-- Require both alternatives to accept the argument and take the union of their results.
  `def either[A, B, S, T](f: (A => S) | (B => T), a: A & B): S | T = f(a)` -/
  | or (left : Call Γ F a S) (right : Call Γ G a T) : Call Γ (.TOr F G) a (.TOr S T)

/-- `Typed Γ e T` derives type `T` for a term `e` in context `Γ`.
`val result: Int = ((x: Int) => x)(42)` -/
inductive Typed : {n : Nat} → (Γ : Ctx) → (term : Trm n) → (typ : Typ n) → Prop where
  /-- Use a stable expression as a term of the same type.
  `def use[T](x: T): T = x` -/
  | pure (h : PureTyped Γ p T) : Typed Γ (.pure p) T
  /-- Type the callee, then use `Call` to determine the result for this argument.
  `def twice[A](f: A => A, x: A): A = f(f(x))` -/
  | apply (fn : Typed Γ e F) (call : Call Γ F a R) : Typed Γ (.apply e a) R
  /-- Spend one evaluation step to remove one `TLater` guard from the result type.
  Scala passes `x` directly. In this calculus, `skip` discharges the delay from `selUpper`.
  `def consume(p: { type Type <: String })(x: p.Type, use: String => Int): Int = use(x)` -/
  | skip (h : Typed Γ e (.TLater T)) : Typed Γ (.skip e) T
  /-- Use a term of type `S` at any supertype `T`.
  `def widenResult(f: Int => String): CharSequence = f(42)` -/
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
