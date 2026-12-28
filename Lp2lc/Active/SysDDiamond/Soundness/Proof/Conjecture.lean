import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Soundness.Conjecture
import «Lp2lc».Active.SysDDiamond.Soundness.Proof.SemTyping

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

open private Pre.AST.sameSyntax Pre.Binded.sameSyntax from «Lp2lc».Active.SysDDiamond.Soundness.SemType
open private Binded.instantiate from «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-- Every lexical reference witness into a serial context points to a binder slot at most `serial`. -/
private theorem underSourceBounded {serial origin}
    (under : Parameters.Under origin { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ }) :
    under.sourceIndex.down ≤ serial := by
  let iterateIncrement {encoding : IndexEncoding} (count : Nat) (start : encoding.Index) : encoding.Index :=
    Nat.rec start (λ _ previous => encoding.inc previous) count
  have reachTarget : ∀ {base target} (witness : Parameters.Under base target),
      ∃ count,
        iterateIncrement count witness.sourceIndex = target.index := by
    intro base target witness
    induction witness with
    | same => exact ⟨0, rfl⟩
    | @lower middle previous ihPrevious =>
      obtain ⟨count, reached⟩ := ihPrevious
      exact ⟨count + 1, congrArg middle.I.inc reached⟩
  have serialIncrement : ∀ (count : Nat) (start : IndexEncoding.Serial.Index),
      (iterateIncrement count start).down = start.down + count := by
    intro count start
    induction count with
    | zero => exact (Nat.add_zero start.down).symm
    | succ rest ihRest =>
      change (iterateIncrement rest start).down + 1 = start.down + (rest + 1)
      rw [ihRest, Nat.add_assoc]
  obtain ⟨count, reached⟩ := reachTarget under
  have sumEquation : under.sourceIndex.down + count = serial := by
    rw [← serialIncrement count under.sourceIndex, reached]
  omega

section

variable {computation : RecOpt ExeVal} {firstPost secondPost step}

/-- Weakening the postcondition of `RecOpt.isSafe` at strictly smaller step indices preserves operational safety. -/
private theorem isSafeMonotone (holdsFirst : computation.isSafe firstPost step)
    (implication : ∀ resultValue subStep,
      subStep < step → firstPost resultValue subStep → secondPost resultValue subStep) :
    computation.isSafe secondPost step := by
  intro fuel budgetBounded
  have outcomeFirst := holdsFirst fuel budgetBounded
  revert outcomeFirst
  cases computation fuel with
  | outOfFuel => exact id
  | yield outcome =>
    cases outcome with
    | none => exact id
    | some resultValue =>
      have positiveBudget : 1 ≤ 3 ^ fuel := Nat.one_le_pow fuel 3 (by decide)
      exact implication resultValue (step - 3 ^ fuel) (by omega)

/-- Two operational safety judgments on the same fuel-bounded computation combine into a conjunctive postcondition. -/
private theorem isSafeConjunction (holdsFirst : computation.isSafe firstPost step)
    (holdsSecond : computation.isSafe secondPost step) :
    computation.isSafe (λ resultValue remStep => firstPost resultValue remStep ∧ secondPost resultValue remStep) step := by
  intro fuel budgetBounded
  have outcomeFirst := holdsFirst fuel budgetBounded
  have outcomeSecond := holdsSecond fuel budgetBounded
  revert outcomeFirst outcomeSecond
  cases computation fuel with
  | outOfFuel => exact λ _ _ => trivial
  | yield outcome =>
    cases outcome with
    | none => exact λ impossible _ => impossible
    | some _ => exact And.intro

end

namespace Pre.AST

/-- Every serial syntax tree matches itself under any reflexive slot relation. -/
private theorem sameSyntaxReflexive {serial label} (syntaxTree : SysDDiamond.AST serial label)
    {related}
    (relatedReflexive : ∀ index,
      related ⟨index⟩ index) :
    Pre.AST.sameSyntax syntaxTree syntaxTree (λ _ => .only) id related := by
  refine @Pre.AST.rec
    (motive_1 := λ params curLabel curBinded =>
      ∀ {curSerial : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨curSerial⟩ })
        {curRelated : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ index,
          curRelated ⟨index⟩ index) →
        Pre.Binded.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation)
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation)
          (λ _ => .only) id curRelated)
    (motive_2 := λ params curLabel curTree =>
      ∀ {curSerial : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨curSerial⟩ })
        {curRelated : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ index,
          curRelated ⟨index⟩ index) →
        Pre.AST.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation)
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation)
          (λ _ => .only) id curRelated)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ } label syntaxTree serial rfl related relatedReflexive
  · intro params curLabel bodyFunction ihBody curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihBody .only rfl curReflexive
  · intro params curSerial paramEquation curRelated _
    subst paramEquation
    trivial
  · intro params curSerial paramEquation curRelated _
    subst paramEquation
    trivial
  · intro params left right ihLeft ihRight curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihLeft rfl curReflexive, ihRight rfl curReflexive⟩
  · intro params left right ihLeft ihRight curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihLeft rfl curReflexive, ihRight rfl curReflexive⟩
  · intro params curSerial paramEquation curRelated _
    subst paramEquation
    trivial
  · intro params repr curSerial paramEquation curRelated _
    subst paramEquation
    rfl
  · intro params input output ihInput ihOutput curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihInput rfl curReflexive, ihOutput rfl curReflexive⟩
  · intro params input output bodyTerm ihInput ihOutput ihBody curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihInput rfl curReflexive, ihOutput rfl curReflexive, ihBody rfl curReflexive⟩
  · intro params output operation ihOutput ihOperation curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihOutput rfl curReflexive, λ repr => ihOperation repr rfl curReflexive⟩
  · intro params lower upper ihLower ihUpper curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihLower rfl curReflexive, ihUpper rfl curReflexive⟩
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params origin carrier under curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact curReflexive under.sourceIndex.down
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params inner ihInner curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ihInner rfl curReflexive
  · intro params fnTerm argTerm ihFunction ihArgument curSerial paramEquation curRelated curReflexive
    subst paramEquation
    exact ⟨ihFunction rfl curReflexive, ihArgument rfl curReflexive⟩

/-- Syntax correspondence is symmetric up to transposing the slot relation. -/
private theorem sameSyntaxSymmetric {leftSerial rightSerial label}
    {left : SysDDiamond.AST leftSerial label} {right : SysDDiamond.AST rightSerial label}
    {related swappedRelated}
    (swapRelation : ∀ source target,
      related source target → swappedRelated ⟨target⟩ source.down)
    (sameLeftRight : Pre.AST.sameSyntax left right (λ _ => .only) id related) :
    Pre.AST.sameSyntax right left (λ _ => .only) id swappedRelated := by
  refine @Pre.AST.rec
    (motive_1 := λ params curLabel curBinded =>
      ∀ {firstSerial secondSerial : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨firstSerial⟩ })
        (otherBinded : SysDDiamond.Binded secondSerial curLabel)
        {curRelated curSwapped : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ source target,
          curRelated source target → curSwapped ⟨target⟩ source.down) →
        Pre.Binded.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation) otherBinded
          (λ _ => .only) id curRelated →
        Pre.Binded.sameSyntax otherBinded
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation)
          (λ _ => .only) id curSwapped)
    (motive_2 := λ params curLabel curTree =>
      ∀ {firstSerial secondSerial : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨firstSerial⟩ })
        (otherTree : SysDDiamond.AST secondSerial curLabel)
        {curRelated curSwapped : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ source target,
          curRelated source target → curSwapped ⟨target⟩ source.down) →
        Pre.AST.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation) otherTree
          (λ _ => .only) id curRelated →
        Pre.AST.sameSyntax otherTree
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation)
          (λ _ => .only) id curSwapped)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    { B := String, I := IndexEncoding.Serial, index := ⟨leftSerial⟩ } label left leftSerial rightSerial rfl right
      related swappedRelated swapRelation sameLeftRight
  · intro params curLabel bodyFunction ihBody firstSerial secondSerial paramEquation otherBinded curRelated curSwapped
      curSwap sameBinded
    subst paramEquation
    obtain ⟨otherBody⟩ := otherBinded
    exact ihBody .only rfl (otherBody .only) curSwap sameBinded
  · intro params firstSerial secondSerial paramEquation otherTree curRelated curSwapped _ sameTree
    subst paramEquation
    cases otherTree <;> trivial
  · intro params firstSerial secondSerial paramEquation otherTree curRelated curSwapped _ sameTree
    subst paramEquation
    cases otherTree <;> trivial
  · intro params left₁ right₁ ihLeft ihRight firstSerial secondSerial paramEquation otherTree curRelated curSwapped
      curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TAnd left₂ right₂ =>
      exact ⟨ihLeft rfl left₂ curSwap sameTree.1, ihRight rfl right₂ curSwap sameTree.2⟩
  · intro params left₁ right₁ ihLeft ihRight firstSerial secondSerial paramEquation otherTree curRelated curSwapped
      curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TOr left₂ right₂ =>
      exact ⟨ihLeft rfl left₂ curSwap sameTree.1, ihRight rfl right₂ curSwap sameTree.2⟩
  · intro params firstSerial secondSerial paramEquation otherTree curRelated curSwapped _ sameTree
    subst paramEquation
    cases otherTree <;> trivial
  · intro params repr₁ firstSerial secondSerial paramEquation otherTree curRelated curSwapped _ sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case lit repr₂ => exact sameTree.symm
  · intro params input₁ output₁ ihInput ihOutput firstSerial secondSerial paramEquation otherTree curRelated curSwapped
      curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TFn input₂ output₂ =>
      exact ⟨ihInput rfl input₂ curSwap sameTree.1, ihOutput rfl output₂ curSwap sameTree.2⟩
  · intro params input₁ output₁ body₁ ihInput ihOutput ihBody firstSerial secondSerial paramEquation otherTree
      curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case fn input₂ output₂ body₂ =>
      exact ⟨ihInput rfl input₂ curSwap sameTree.1, ihOutput rfl output₂ curSwap sameTree.2.1,
        ihBody rfl body₂ curSwap sameTree.2.2⟩
  · intro params output₁ operation₁ ihOutput ihOperation firstSerial secondSerial paramEquation otherTree curRelated
      curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case fnPrimitive output₂ operation₂ =>
      exact ⟨ihOutput rfl output₂ curSwap sameTree.1,
        λ repr => ihOperation repr rfl (operation₂ repr) curSwap (sameTree.2 repr)⟩
  · intro params lower₁ upper₁ ihLower ihUpper firstSerial secondSerial paramEquation otherTree curRelated curSwapped
      curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TOnlyMember lower₂ upper₂ =>
      exact ⟨ihLower rfl lower₂ curSwap sameTree.1, ihUpper rfl upper₂ curSwap sameTree.2⟩
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TOnlySelection inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TSingleton inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case onlyTypeDef inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case val inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params origin₁ carrier₁ under₁ firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap
      sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case ref under₂ => exact curSwap under₁.sourceIndex under₂.sourceIndex.down sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case TLater inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case skip inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params inner₁ ihInner firstSerial secondSerial paramEquation otherTree curRelated curSwapped curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case pure inner₂ => exact ihInner rfl inner₂ curSwap sameTree
  · intro params fn₁ arg₁ ihFunction ihArgument firstSerial secondSerial paramEquation otherTree curRelated curSwapped
      curSwap sameTree
    subst paramEquation
    cases otherTree <;> try exact False.elim sameTree
    case apply fn₂ arg₂ =>
      exact ⟨ihFunction rfl fn₂ curSwap sameTree.1, ihArgument rfl arg₂ curSwap sameTree.2⟩

/-- Syntax correspondence composes transitively along relational composition of slot correspondences. -/
private theorem sameSyntaxTransitive {firstSerial secondSerial thirdSerial label}
    {first : SysDDiamond.AST firstSerial label} {second : SysDDiamond.AST secondSerial label}
    {third : SysDDiamond.AST thirdSerial label}
    {firstRelated secondRelated composedRelated}
    (composeRelation : ∀ source middle target,
      firstRelated source middle → secondRelated ⟨middle⟩ target → composedRelated source target)
    (sameFirstSecond : Pre.AST.sameSyntax first second (λ _ => .only) id firstRelated)
    (sameSecondThird : Pre.AST.sameSyntax second third (λ _ => .only) id secondRelated) :
    Pre.AST.sameSyntax first third (λ _ => .only) id composedRelated := by
  refine @Pre.AST.rec
    (motive_1 := λ params curLabel curBinded =>
      ∀ {serial₁ serial₂ serial₃ : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨serial₁⟩ })
        (middleBinded : SysDDiamond.Binded serial₂ curLabel)
        (targetBinded : SysDDiamond.Binded serial₃ curLabel)
        {rel₁₂ rel₂₃ rel₁₃ : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ source middle target,
          rel₁₂ source middle → rel₂₃ ⟨middle⟩ target → rel₁₃ source target) →
        Pre.Binded.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation) middleBinded
          (λ _ => .only) id rel₁₂ →
        Pre.Binded.sameSyntax middleBinded targetBinded (λ _ => .only) id rel₂₃ →
        Pre.Binded.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.Binded target curLabel) curBinded paramEquation) targetBinded
          (λ _ => .only) id rel₁₃)
    (motive_2 := λ params curLabel curTree =>
      ∀ {serial₁ serial₂ serial₃ : Nat}
        (paramEquation : params = { B := String, I := IndexEncoding.Serial, index := ⟨serial₁⟩ })
        (middleTree : SysDDiamond.AST serial₂ curLabel)
        (targetTree : SysDDiamond.AST serial₃ curLabel)
        {rel₁₂ rel₂₃ rel₁₃ : IndexEncoding.Serial.Index → Nat → Prop},
        (∀ source middle target,
          rel₁₂ source middle → rel₂₃ ⟨middle⟩ target → rel₁₃ source target) →
        Pre.AST.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation) middleTree
          (λ _ => .only) id rel₁₂ →
        Pre.AST.sameSyntax middleTree targetTree (λ _ => .only) id rel₂₃ →
        Pre.AST.sameSyntax
          (Eq.rec (motive := λ target _ => Pre.AST target curLabel) curTree paramEquation) targetTree
          (λ _ => .only) id rel₁₃)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    { B := String, I := IndexEncoding.Serial, index := ⟨firstSerial⟩ } label first firstSerial secondSerial thirdSerial
      rfl second third firstRelated secondRelated composedRelated composeRelation sameFirstSecond sameSecondThird
  · intro params curLabel body₁ ihBody serial₁ serial₂ serial₃ paramEquation middleBinded targetBinded rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    obtain ⟨body₂⟩ := middleBinded
    obtain ⟨body₃⟩ := targetBinded
    exact ihBody .only rfl (body₂ .only) (body₃ .only) curCompose same₁₂ same₂₃
  · intro params serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃ _ same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    cases targetTree <;> trivial
  · intro params serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃ _ same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    cases targetTree <;> trivial
  · intro params left₁ right₁ ihLeft ihRight serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TAnd left₂ right₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TAnd left₃ right₃ =>
        exact ⟨ihLeft rfl left₂ left₃ curCompose same₁₂.1 same₂₃.1,
          ihRight rfl right₂ right₃ curCompose same₁₂.2 same₂₃.2⟩
  · intro params left₁ right₁ ihLeft ihRight serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TOr left₂ right₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TOr left₃ right₃ =>
        exact ⟨ihLeft rfl left₂ left₃ curCompose same₁₂.1 same₂₃.1,
          ihRight rfl right₂ right₃ curCompose same₁₂.2 same₂₃.2⟩
  · intro params serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃ _ same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    cases targetTree <;> trivial
  · intro params repr₁ serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃ _ same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case lit repr₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case lit repr₃ => exact same₁₂.trans same₂₃
  · intro params input₁ output₁ ihInput ihOutput serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TFn input₂ output₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TFn input₃ output₃ =>
        exact ⟨ihInput rfl input₂ input₃ curCompose same₁₂.1 same₂₃.1,
          ihOutput rfl output₂ output₃ curCompose same₁₂.2 same₂₃.2⟩
  · intro params input₁ output₁ body₁ ihInput ihOutput ihBody serial₁ serial₂ serial₃ paramEquation middleTree
      targetTree rel₁₂ rel₂₃ rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case fn input₂ output₂ body₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case fn input₃ output₃ body₃ =>
        exact ⟨ihInput rfl input₂ input₃ curCompose same₁₂.1 same₂₃.1,
          ihOutput rfl output₂ output₃ curCompose same₁₂.2.1 same₂₃.2.1,
          ihBody rfl body₂ body₃ curCompose same₁₂.2.2 same₂₃.2.2⟩
  · intro params output₁ operation₁ ihOutput ihOperation serial₁ serial₂ serial₃ paramEquation middleTree targetTree
      rel₁₂ rel₂₃ rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case fnPrimitive output₂ operation₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case fnPrimitive output₃ operation₃ =>
        exact ⟨ihOutput rfl output₂ output₃ curCompose same₁₂.1 same₂₃.1,
          λ repr => ihOperation repr rfl (operation₂ repr) (operation₃ repr) curCompose (same₁₂.2 repr) (same₂₃.2 repr)⟩
  · intro params lower₁ upper₁ ihLower ihUpper serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TOnlyMember lower₂ upper₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TOnlyMember lower₃ upper₃ =>
        exact ⟨ihLower rfl lower₂ lower₃ curCompose same₁₂.1 same₂₃.1,
          ihUpper rfl upper₂ upper₃ curCompose same₁₂.2 same₂₃.2⟩
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TOnlySelection inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TOnlySelection inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TSingleton inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TSingleton inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case onlyTypeDef inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case onlyTypeDef inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case val inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case val inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params origin₁ carrier₁ under₁ serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case ref under₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case ref under₃ =>
        exact curCompose under₁.sourceIndex under₂.sourceIndex.down under₃.sourceIndex.down same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case TLater inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case TLater inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case skip inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case skip inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params inner₁ ihInner serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃ rel₁₃
      curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case pure inner₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case pure inner₃ => exact ihInner rfl inner₂ inner₃ curCompose same₁₂ same₂₃
  · intro params fn₁ arg₁ ihFunction ihArgument serial₁ serial₂ serial₃ paramEquation middleTree targetTree rel₁₂ rel₂₃
      rel₁₃ curCompose same₁₂ same₂₃
    subst paramEquation
    cases middleTree <;> try exact False.elim same₁₂
    case apply fn₂ arg₂ =>
      cases targetTree <;> try exact False.elim same₂₃
      case apply fn₃ arg₃ =>
        exact ⟨ihFunction rfl fn₂ fn₃ curCompose same₁₂.1 same₂₃.1,
          ihArgument rfl arg₂ arg₃ curCompose same₁₂.2 same₂₃.2⟩

end Pre.AST

namespace ExeBindings

/-- Relates lexical reference slots `source` and `target` across two closures `(leftSerial, leftEnv)` and
`(rightSerial, rightEnv)`: free slots (`≤ serial`) compare captured values by `ExeVal.sameValue`, while locally bound
slots (`> serial`) compare their relative binder offsets. -/
private def sameSlot (leftEnv : ExeBindings) (leftSerial : Nat) (rightEnv : ExeBindings) (rightSerial : Nat)
    (source target : Nat) : Prop :=
  match source - leftSerial, target - rightSerial with
  | 0, 0 =>
    match leftEnv source, rightEnv target with
    | some leftEntry, some rightEntry => leftEntry.sameValue rightEntry
    | none, none => source = target
    | _, _ => False
  | firstOffset, secondOffset => firstOffset = secondOffset

/-- Extending both environments at their respective next binder slots with `sameValue`-related arguments shifts
`sameSlot` from `(leftSerial, rightSerial)` to `(leftSerial + 1, rightSerial + 1)`. -/
private theorem sameSlotExtend {leftEnv : ExeBindings} {rightEnv leftSerial rightSerial}
    {leftArgument rightArgument source target}
    (sameArgument : leftArgument.sameValue rightArgument)
    (sameBefore : leftEnv.sameSlot leftSerial rightEnv rightSerial source target) :
    ExeBindings.sameSlot (leftEnv.set (leftSerial + 1) leftArgument) (leftSerial + 1)
      (rightEnv.set (rightSerial + 1) rightArgument) (rightSerial + 1) source target := by
  by_cases sourceBounded : source ≤ leftSerial
  · have leftZero : source - leftSerial = 0 := Nat.sub_eq_zero_of_le sourceBounded
    cases rightDiff : target - rightSerial with
    | succ nextOffset =>
      simp only [sameSlot, leftZero, rightDiff] at sameBefore
      omega
    | zero =>
      have targetBounded : target ≤ rightSerial := by omega
      have nextLeftZero : source - (leftSerial + 1) = 0 := by omega
      have nextRightZero : target - (rightSerial + 1) = 0 := by omega
      have leftDistinct : leftSerial + 1 ≠ source := by omega
      have rightDistinct : rightSerial + 1 ≠ target := by omega
      simp only [sameSlot, leftZero, rightDiff] at sameBefore
      simp only [sameSlot, nextLeftZero, nextRightZero]
      change (match (if leftSerial + 1 = source then some leftArgument else leftEnv source),
          (if rightSerial + 1 = target then some rightArgument else rightEnv target) with
        | some leftEntry, some rightEntry => leftEntry.sameValue rightEntry
        | none, none => source = target
        | _, _ => False)
      simp only [leftDistinct, rightDistinct, ↓reduceIte]
      exact sameBefore
  · by_cases sourceAtNext : source = leftSerial + 1
    · have leftOne : source - leftSerial = 1 := by omega
      have targetAtNext : target = rightSerial + 1 := by
        simp only [sameSlot, leftOne] at sameBefore
        cases rightDiff : target - rightSerial with
        | zero =>
          rw [rightDiff] at sameBefore
          omega
        | succ nextOffset =>
          rw [rightDiff] at sameBefore
          omega
      subst sourceAtNext targetAtNext
      have leftSelf : (leftEnv.set (leftSerial + 1) leftArgument) (leftSerial + 1) = some leftArgument := by
        change (if leftSerial + 1 = leftSerial + 1 then some leftArgument else leftEnv (leftSerial + 1)) =
          some leftArgument
        simp only [↓reduceIte]
      have rightSelf : (rightEnv.set (rightSerial + 1) rightArgument) (rightSerial + 1) = some rightArgument := by
        change (if rightSerial + 1 = rightSerial + 1 then some rightArgument else rightEnv (rightSerial + 1)) =
          some rightArgument
        simp only [↓reduceIte]
      dsimp only [sameSlot]
      rw [Nat.sub_self, Nat.sub_self, leftSelf, rightSelf]
      exact sameArgument
    · have leftOffset : source - leftSerial = (source - leftSerial - 2) + 2 := by omega
      have nextLeftOffset : source - (leftSerial + 1) = (source - leftSerial - 2) + 1 := by omega
      have targetOffset : target - rightSerial = (source - leftSerial - 2) + 2 := by
        dsimp only [sameSlot] at sameBefore
        rw [leftOffset] at sameBefore
        cases rightDiff : target - rightSerial with
        | zero =>
          rw [rightDiff] at sameBefore
          nomatch sameBefore
        | succ nextOffset =>
          rw [rightDiff] at sameBefore
          exact sameBefore.symm
      have nextRightOffset : target - (rightSerial + 1) = (source - leftSerial - 2) + 1 := by omega
      dsimp only [sameSlot]
      rw [nextLeftOffset, nextRightOffset]
      rfl

end ExeBindings

-- Closure elimination exposes the underlying type when tactics match implicit arguments.
attribute [local implicit_reducible] ExeVal CompilerTyp

namespace ExeVal

/-- Characterizes `ExeVal.sameValue` directly in terms of `Pre.AST.sameSyntax` and `ExeBindings.sameSlot`. -/
private theorem sameValueUnfold (left right : ExeVal) :
    (left.sameValue right ↔
      Pre.AST.sameSyntax left.value right.value (λ _ => .only) id
        (λ source target =>
          ExeBindings.sameSlot left.captured left.serial right.captured right.serial source.down target) : Prop) := by
  cases left with
  | mk leftSerial leftVal leftEnv =>
    have sameRelation :
        (λ (source : IndexEncoding.Serial.Index) (target : Nat) =>
          match source.down - leftSerial, target - right.serial with
          | 0, 0 =>
            match
              (Closure.rec_1 (T := (Val ·)) (motive_1 := λ _ => ExeVal → Prop)
                (motive_2 := λ _ => NatBindings (ExeVal → Prop))
                (λ serial value _ captured other =>
                  Pre.AST.sameSyntax value other.value (λ _ => .only) id (λ innerSource innerTarget =>
                    match innerSource.down - serial, innerTarget - other.serial with
                    | 0, 0 =>
                      match captured innerSource.down, other.captured innerTarget with
                      | some compare, some found => compare found
                      | none, none => innerSource.down = innerTarget
                      | _, _ => False
                    | first, second => first = second))
                .empty (λ _ index _ previous compare => previous.set index compare) leftEnv) source.down,
              right.captured target with
            | some compare, some found => compare found
            | none, none => source.down = target
            | _, _ => False
          | first, second => first = second) =
        (λ source target => ExeBindings.sameSlot leftEnv leftSerial right.captured right.serial source.down target) := by
      funext source target
      apply propext
      dsimp only [ExeBindings.sameSlot]
      cases source.down - leftSerial with
      | zero =>
        cases target - right.serial with
        | zero =>
          induction leftEnv with
          | empty =>
            dsimp only [NatBindings.get]
            cases right.captured target <;> exact Iff.rfl
          | set rest key entry ihRest =>
            change (match (if key = source.down then some (ExeVal.sameValue entry) else _), right.captured target with
                | some compare, some found => compare found
                | none, none => source.down = target
                | _, _ => False) ↔
              (match (if key = source.down then some entry else rest source.down), right.captured target with
                | some leftEntry, some rightEntry => ExeVal.sameValue leftEntry rightEntry
                | none, none => source.down = target
                | _, _ => False)
            by_cases sameKey : key = source.down
            · simp only [sameKey, ↓reduceIte]
              cases right.captured target <;> exact Iff.rfl
            · simp only [sameKey, ↓reduceIte]
              exact ihRest
        | succ _ => exact Iff.rfl
      | succ _ =>
        cases target - right.serial with
        | zero => exact Iff.rfl
        | succ _ => exact Iff.rfl
    exact Eq.to_iff (congrArg (Pre.AST.sameSyntax leftVal right.value (λ _ => .only) id) sameRelation)

/-- Every runtime closure is related to itself by `ExeVal.sameValue`. -/
private theorem sameValueReflexive (val : ExeVal) : val.sameValue val := by
  refine @Closure.rec (Val ·)
    (motive_1 := λ curVal => ExeVal.sameValue curVal curVal)
    (motive_2 := λ curEnv =>
      ∀ slot entry,
        curEnv slot = some entry → ExeVal.sameValue entry entry)
    ?_ ?_ ?_ val
  · intro curSerial curValue curEnv ihEnv
    rw [sameValueUnfold]
    refine Pre.AST.sameSyntaxReflexive curValue (λ index => ?_)
    dsimp only [ExeBindings.sameSlot]
    cases diffCase : index - curSerial with
    | zero =>
      cases entryCase : curEnv index with
      | none => rfl
      | some entry => exact ihEnv index entry entryCase
    | succ _ => rfl
  · intro slot entry lookup
    cases lookup
  · intro rest key entry ihRest ihEntry slot found lookup
    change (if key = slot then some entry else rest slot) = some found at lookup
    by_cases sameKey : key = slot
    · simp only [sameKey, ↓reduceIte] at lookup
      injection lookup with entryEq
      subst entryEq
      exact ihEntry
    · simp only [sameKey, ↓reduceIte] at lookup
      exact ihRest slot found lookup

/-- Singleton value equivalence `ExeVal.sameValue` is symmetric. -/
private theorem sameValueSymmetric {left : ExeVal} {right} (sameLeftRight : left.sameValue right) :
    right.sameValue left := by
  revert right sameLeftRight
  refine @Closure.rec (Val ·)
    (motive_1 := λ curLeft =>
      ∀ otherVal,
        ExeVal.sameValue curLeft otherVal → ExeVal.sameValue otherVal curLeft)
    (motive_2 := λ curEnv =>
      ∀ slot entry otherVal,
        curEnv slot = some entry → ExeVal.sameValue entry otherVal → ExeVal.sameValue otherVal entry)
    ?_ ?_ ?_ left
  · intro leftSerial leftVal leftEnv ihEnv otherVal sameClosure
    cases otherVal with
    | mk rightSerial rightVal rightEnv =>
      rw [sameValueUnfold] at sameClosure ⊢
      refine Pre.AST.sameSyntaxSymmetric (λ source target slotRelated => ?_) sameClosure
      simp only [ExeBindings.sameSlot] at slotRelated ⊢
      cases leftDiff : source.down - leftSerial with
      | zero =>
        rw [leftDiff] at slotRelated
        cases rightDiff : target - rightSerial with
        | zero =>
          rw [rightDiff] at slotRelated
          cases leftLookup : leftEnv source.down with
          | none =>
            rw [leftLookup] at slotRelated
            cases rightLookup : rightEnv target with
            | none =>
              rw [rightLookup] at slotRelated
              exact slotRelated.symm
            | some _ =>
              rw [rightLookup] at slotRelated
              exact False.elim slotRelated
          | some leftEntry =>
            rw [leftLookup] at slotRelated
            cases rightLookup : rightEnv target with
            | none =>
              rw [rightLookup] at slotRelated
              exact False.elim slotRelated
            | some rightEntry =>
              rw [rightLookup] at slotRelated
              exact ihEnv source.down leftEntry rightEntry leftLookup slotRelated
        | succ _ =>
          rw [rightDiff] at slotRelated
          exact slotRelated.symm
      | succ _ =>
        rw [leftDiff] at slotRelated
        cases rightDiff : target - rightSerial with
        | zero =>
          rw [rightDiff] at slotRelated
          exact slotRelated.symm
        | succ _ =>
          rw [rightDiff] at slotRelated
          exact slotRelated.symm
  · intro slot entry otherVal lookup _
    cases lookup
  · intro rest key entry ihRest ihEntry slot found otherVal lookup sameEntry
    change (if key = slot then some entry else rest slot) = some found at lookup
    by_cases sameKey : key = slot
    · simp only [sameKey, ↓reduceIte] at lookup
      injection lookup with entryEq
      subst entryEq
      exact ihEntry otherVal sameEntry
    · simp only [sameKey, ↓reduceIte] at lookup
      exact ihRest slot found otherVal lookup sameEntry

/-- Singleton value equivalence `ExeVal.sameValue` is transitive. -/
private theorem sameValueTransitive {first : ExeVal} {second third}
    (sameFirstSecond : first.sameValue second) (sameSecondThird : second.sameValue third) :
    first.sameValue third := by
  revert second third sameFirstSecond sameSecondThird
  refine @Closure.rec (Val ·)
    (motive_1 := λ curFirst =>
      ∀ middleVal finalVal,
        ExeVal.sameValue curFirst middleVal → ExeVal.sameValue middleVal finalVal →
          ExeVal.sameValue curFirst finalVal)
    (motive_2 := λ curEnv =>
      ∀ slot entry middleVal finalVal,
        curEnv slot = some entry → ExeVal.sameValue entry middleVal → ExeVal.sameValue middleVal finalVal →
          ExeVal.sameValue entry finalVal)
    ?_ ?_ ?_ first
  · intro firstSerial firstVal firstEnv ihEnv middleVal finalVal same₁₂ same₂₃
    cases middleVal with
    | mk secondSerial secondVal secondEnv =>
      cases finalVal with
      | mk thirdSerial thirdVal thirdEnv =>
        rw [sameValueUnfold] at same₁₂ same₂₃ ⊢
        refine Pre.AST.sameSyntaxTransitive (λ source middle target rel₁₂ rel₂₃ => ?_) same₁₂ same₂₃
        simp only [ExeBindings.sameSlot] at rel₁₂ rel₂₃ ⊢
        cases diff₁ : source.down - firstSerial with
        | zero =>
          rw [diff₁] at rel₁₂
          cases diff₂ : middle - secondSerial with
          | zero =>
            rw [diff₂] at rel₁₂ rel₂₃
            cases diff₃ : target - thirdSerial with
            | zero =>
              rw [diff₃] at rel₂₃
              cases lookup₁ : firstEnv source.down with
              | none =>
                rw [lookup₁] at rel₁₂
                cases lookup₂ : secondEnv middle with
                | none =>
                  rw [lookup₂] at rel₁₂ rel₂₃
                  cases lookup₃ : thirdEnv target with
                  | none =>
                    rw [lookup₃] at rel₂₃
                    exact rel₁₂.trans rel₂₃
                  | some _ =>
                    rw [lookup₃] at rel₂₃
                    exact False.elim rel₂₃
                | some _ =>
                  rw [lookup₂] at rel₁₂
                  exact False.elim rel₁₂
              | some entry₁ =>
                rw [lookup₁] at rel₁₂
                cases lookup₂ : secondEnv middle with
                | none =>
                  rw [lookup₂] at rel₁₂
                  exact False.elim rel₁₂
                | some entry₂ =>
                  rw [lookup₂] at rel₁₂ rel₂₃
                  cases lookup₃ : thirdEnv target with
                  | none =>
                    rw [lookup₃] at rel₂₃
                    exact False.elim rel₂₃
                  | some entry₃ =>
                    rw [lookup₃] at rel₂₃
                    exact ihEnv source.down entry₁ entry₂ entry₃ lookup₁ rel₁₂ rel₂₃
            | succ _ =>
              rw [diff₃] at rel₂₃
              nomatch rel₂₃
          | succ _ =>
            rw [diff₂] at rel₁₂
            nomatch rel₁₂
        | succ _ =>
          rw [diff₁] at rel₁₂
          cases diff₂ : middle - secondSerial with
          | zero =>
            rw [diff₂] at rel₁₂
            nomatch rel₁₂
          | succ _ =>
            rw [diff₂] at rel₁₂ rel₂₃
            cases diff₃ : target - thirdSerial with
            | zero =>
              rw [diff₃] at rel₂₃
              nomatch rel₂₃
            | succ _ =>
              rw [diff₃] at rel₂₃
              exact rel₁₂.trans rel₂₃
  · intro slot entry middleVal finalVal lookup _ _
    cases lookup
  · intro rest key entry ihRest ihEntry slot found middleVal finalVal lookup same₁₂ same₂₃
    change (if key = slot then some entry else rest slot) = some found at lookup
    by_cases sameKey : key = slot
    · simp only [sameKey, ↓reduceIte] at lookup
      injection lookup with entryEq
      subst entryEq
      exact ihEntry middleVal finalVal same₁₂ same₂₃
    · simp only [sameKey, ↓reduceIte] at lookup
      exact ihRest slot found middleVal finalVal lookup same₁₂ same₂₃

end ExeVal

namespace Pure

/-- Evaluating two pure expressions related by `sameSyntax` under `sameSlot` environments either fails on both sides or
produces `sameValue`-related runtime closures. -/
private theorem evaluateSameSyntax {leftSerial rightSerial}
    {leftPath : Pure leftSerial} {rightPath : Pure rightSerial}
    {leftEnv rightEnv}
    (samePath : Pre.AST.sameSyntax leftPath rightPath (λ _ => .only) id
      (λ source target => leftEnv.sameSlot leftSerial rightEnv rightSerial source.down target)) :
    (leftPath.evaluate leftEnv = none ∧ rightPath.evaluate rightEnv = none) ∨
      ∃ leftVal rightVal,
        leftPath.evaluate leftEnv = some leftVal ∧
          rightPath.evaluate rightEnv = some rightVal ∧
          leftVal.sameValue rightVal := by
  cases leftPath with
  | val leftInner =>
    cases rightPath with
    | val rightInner =>
      refine .inr ⟨⟨leftSerial, leftInner, leftEnv⟩, ⟨rightSerial, rightInner, rightEnv⟩, rfl, rfl, ?_⟩
      exact (ExeVal.sameValueUnfold _ _).mpr samePath
    | ref _ _ => exact False.elim samePath
  | ref _ leftUnder =>
    cases rightPath with
    | val _ => exact False.elim samePath
    | ref _ rightUnder =>
      change leftEnv.sameSlot leftSerial rightEnv rightSerial
        leftUnder.sourceIndex.down rightUnder.sourceIndex.down at samePath
      dsimp only [ExeBindings.sameSlot] at samePath
      have leftZero : leftUnder.sourceIndex.down - leftSerial = 0 :=
        Nat.sub_eq_zero_of_le (underSourceBounded leftUnder)
      have rightZero : rightUnder.sourceIndex.down - rightSerial = 0 :=
        Nat.sub_eq_zero_of_le (underSourceBounded rightUnder)
      rw [leftZero, rightZero] at samePath
      simp only [Pure.evaluate]
      cases leftLookup : leftEnv leftUnder.sourceIndex.down with
      | none =>
        rw [leftLookup] at samePath
        cases rightLookup : rightEnv rightUnder.sourceIndex.down with
        | none => exact .inl ⟨rfl, rfl⟩
        | some _ =>
          rw [rightLookup] at samePath
          exact False.elim samePath
      | some leftEntry =>
        rw [leftLookup] at samePath
        cases rightLookup : rightEnv rightUnder.sourceIndex.down with
        | none =>
          rw [rightLookup] at samePath
          exact False.elim samePath
        | some rightEntry =>
          rw [rightLookup] at samePath
          exact .inr ⟨leftEntry, rightEntry, rfl, rfl, samePath⟩

end Pure

/-- Relates two fuel-bounded evaluation outcomes when both run out of fuel, both get stuck, or both yield
`ExeVal.sameValue`-equivalent runtime values. -/
private def sameEvaluationOutcome (leftOutcome rightOutcome : Rec.Outcome (Option ExeVal)) : Prop :=
  (leftOutcome = .outOfFuel ∧ rightOutcome = .outOfFuel) ∨
    (leftOutcome = .yield none ∧ rightOutcome = .yield none) ∨
    ∃ leftResult rightResult,
      leftOutcome = .yield (some leftResult) ∧
        rightOutcome = .yield (some rightResult) ∧
        leftResult.sameValue rightResult

mutual

/-- Evaluating two terms related by `sameSyntax` under `sameSlot` environments yields equivalent outcomes up to
`ExeVal.sameValue` at every fuel bound. -/
private theorem Trm.evaluateSameSyntax {leftSerial rightSerial}
    {leftTerm : Trm leftSerial} {rightTerm : Trm rightSerial}
    {leftEnv rightEnv}
    (sameTerm : Pre.AST.sameSyntax leftTerm rightTerm (λ _ => .only) id
      (λ source target => leftEnv.sameSlot leftSerial rightEnv rightSerial source.down target))
    (fuel : Nat) :
    sameEvaluationOutcome (leftTerm.evaluate leftEnv fuel) (rightTerm.evaluate rightEnv fuel) := by
  cases fuel with
  | zero =>
    exact .inl ⟨by simp only [Trm.evaluate], by simp only [Trm.evaluate]⟩
  | succ rest =>
    cases leftTerm with
    | pure leftPath =>
      cases rightTerm <;> try exact False.elim sameTerm
      case pure rightPath =>
        rcases Pure.evaluateSameSyntax sameTerm with
          ⟨leftNone, rightNone⟩ | ⟨leftVal, rightVal, leftEq, rightEq, sameVal⟩
        · exact .inr (.inl ⟨by simp only [Trm.evaluate, leftNone], by simp only [Trm.evaluate, rightNone]⟩)
        · exact .inr (.inr ⟨leftVal, rightVal, by simp only [Trm.evaluate, leftEq],
            by simp only [Trm.evaluate, rightEq], sameVal⟩)
    | skip leftInner =>
      cases rightTerm <;> try exact False.elim sameTerm
      case skip rightInner =>
        dsimp only [Pre.AST.sameSyntax] at sameTerm
        simpa only [Trm.evaluate] using Trm.evaluateSameSyntax sameTerm rest
    | apply leftCallee leftArgument =>
      cases rightTerm <;> try exact False.elim sameTerm
      case apply rightCallee rightArgument =>
        simp only [Trm.evaluate]
        rcases Trm.evaluateSameSyntax sameTerm.1 rest with
          ⟨leftOut, rightOut⟩ | ⟨leftStuck, rightStuck⟩ | ⟨fnVal₁, fnVal₂, leftFnEq, rightFnEq, sameFn⟩
        · rw [leftOut, rightOut]
          exact .inl ⟨rfl, rfl⟩
        · rw [leftStuck, rightStuck]
          exact .inr (.inl ⟨rfl, rfl⟩)
        · rw [leftFnEq, rightFnEq]
          simp only [Rec.Outcome.flatMap, Option.elim]
          rcases Trm.evaluateSameSyntax sameTerm.2 rest with
            ⟨argOut₁, argOut₂⟩ | ⟨argStuck₁, argStuck₂⟩ | ⟨argVal₁, argVal₂, leftArgEq, rightArgEq, sameArg⟩
          · rw [argOut₁, argOut₂]
            exact .inl ⟨rfl, rfl⟩
          · rw [argStuck₁, argStuck₂]
            exact .inr (.inl ⟨rfl, rfl⟩)
          · rw [leftArgEq, rightArgEq]
            exact ExeVal.applySameValue sameFn sameArg rest
termination_by (fuel, 0)

/-- Applying `sameValue`-related callees to `sameValue`-related arguments yields equivalent evaluation outcomes up to
`ExeVal.sameValue` at every fuel bound. -/
private theorem ExeVal.applySameValue {leftFunction : ExeVal} {rightFunction}
    {leftArgument rightArgument}
    (sameFunction : leftFunction.sameValue rightFunction)
    (sameArgument : leftArgument.sameValue rightArgument) (fuel : Nat) :
    sameEvaluationOutcome (leftFunction.apply leftArgument fuel) (rightFunction.apply rightArgument fuel) := by
  cases leftFunction with
  | mk serial₁ val₁ env₁ =>
    cases rightFunction with
    | mk serial₂ val₂ env₂ =>
      rw [ExeVal.sameValueUnfold] at sameFunction
      cases val₁ <;> cases val₂ <;> try exact False.elim sameFunction
      case fn.fn body₁ _ _ body₂ =>
        obtain ⟨bodyFn₁⟩ := body₁
        have sameBody : Pre.AST.sameSyntax (bodyFn₁ .only) (body₂.apply .only) (λ _ => .only) id
            (λ source target =>
              ExeBindings.sameSlot (env₁.set (serial₁ + 1) leftArgument) (serial₁ + 1)
                (env₂.set (serial₂ + 1) rightArgument) (serial₂ + 1) source.down target) :=
          Pre.AST.sameSyntaxTransitive
            (secondRelated := λ source target => source.down = target)
            (λ source _ target slotRel eqRel => by
              subst eqRel
              exact ExeBindings.sameSlotExtend sameArgument slotRel)
            sameFunction.2.2
            (Pre.AST.sameSyntaxReflexive (body₂.apply .only) (λ _ => rfl))
        simpa only [ExeVal.apply, Pre.Binded.apply] using Trm.evaluateSameSyntax sameBody fuel
      case fnPrimitive.fnPrimitive operation₁ _ operation₂ =>
        cases leftArgument with
        | mk argSerial₁ argVal₁ argEnv₁ =>
          cases rightArgument with
          | mk argSerial₂ argVal₂ argEnv₂ =>
            rw [ExeVal.sameValueUnfold] at sameArgument
            cases argVal₁ <;> cases argVal₂ <;> try exact False.elim sameArgument
            case lit.lit repr₁ repr₂ =>
              change repr₁ = repr₂ at sameArgument
              subst sameArgument
              simp only [ExeVal.apply]
              exact .inr (.inr ⟨⟨serial₁, operation₁ repr₁, env₁⟩, ⟨serial₂, operation₂ repr₁, env₂⟩,
                rfl, rfl, (ExeVal.sameValueUnfold _ _).mpr (sameFunction.2 repr₁)⟩)
            all_goals exact .inr (.inl ⟨by simp only [ExeVal.apply], by simp only [ExeVal.apply]⟩)
      all_goals exact .inr (.inl ⟨by simp only [ExeVal.apply], by simp only [ExeVal.apply]⟩)
termination_by (fuel, 1)

end

namespace Typ

/-- Relating two types by `sameSyntax` under `sameSlot` environments and two runtime values by `sameValue` preserves
semantic satisfaction at every step index. -/
private theorem sameSyntaxSatisfaction {leftSerial rightSerial}
    {leftTyp : Typ leftSerial} {rightTyp : Typ rightSerial}
    {leftEnv rightEnv} {leftVal : ExeVal} {rightVal step}
    (sameTyp : Pre.AST.sameSyntax leftTyp rightTyp (λ _ => .only) id
      (λ source target => leftEnv.sameSlot leftSerial rightEnv rightSerial source.down target))
    (sameVal : leftVal.sameValue rightVal) :
    (leftVal.canInhabit ⟨_, leftTyp, leftEnv⟩ step ↔
      rightVal.canInhabit ⟨_, rightTyp, rightEnv⟩ step : Prop) :=
  match leftTyp with
  | .TTop => by
    cases rightTyp <;> try exact False.elim sameTyp
    unfold ExeVal.canInhabit
    exact Iff.rfl
  | .TBot => by
    cases rightTyp <;> try exact False.elim sameTyp
    unfold ExeVal.canInhabit
    exact Iff.rfl
  | .TAnd left₁ left₂ => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TAnd right₁ right₂ =>
      unfold ExeVal.canInhabit
      exact and_congr
        (sameSyntaxSatisfaction sameTyp.1 sameVal)
        (sameSyntaxSatisfaction sameTyp.2 sameVal)
  | .TOr left₁ left₂ => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TOr right₁ right₂ =>
      unfold ExeVal.canInhabit
      exact or_congr
        (sameSyntaxSatisfaction sameTyp.1 sameVal)
        (sameSyntaxSatisfaction sameTyp.2 sameVal)
  | .TLit => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TLit =>
      have sameValSyntax := (ExeVal.sameValueUnfold leftVal rightVal).mp sameVal
      unfold ExeVal.canInhabit
      cases leftValCase : leftVal.value <;> cases rightValCase : rightVal.value <;>
        rw [leftValCase, rightValCase] at sameValSyntax <;>
        first | exact Iff.rfl | exact False.elim sameValSyntax
  | .TSingleton leftPath => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TSingleton rightPath =>
      unfold ExeVal.canInhabit
      rcases Pure.evaluateSameSyntax sameTyp with
        ⟨leftNone, rightNone⟩ | ⟨expected₁, expected₂, leftEval, rightEval, sameExpected⟩
      · rw [leftNone, rightNone]
      · rw [leftEval, rightEval]
        exact ⟨λ expLeft => ExeVal.sameValueTransitive (ExeVal.sameValueSymmetric sameExpected)
          (ExeVal.sameValueTransitive expLeft sameVal),
          λ expRight => ExeVal.sameValueTransitive sameExpected
            (ExeVal.sameValueTransitive expRight (ExeVal.sameValueSymmetric sameVal))⟩
  | .TLater leftInner => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TLater rightInner =>
      unfold ExeVal.canInhabit
      exact forall_congr' (λ nextStep => forall_congr' (λ nextStepStrict =>
        sameSyntaxSatisfaction sameTyp sameVal))
  | .TOnlySelection leftPath => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TOnlySelection rightPath =>
      unfold ExeVal.canInhabit
      rcases Pure.evaluateSameSyntax sameTyp with
        ⟨leftNone, rightNone⟩ | ⟨memberVal₁, memberVal₂, leftEval, rightEval, sameMember⟩
      · rw [leftNone, rightNone]
      · rw [leftEval, rightEval]
        cases memberVal₁ with
        | mk mSerial₁ mVal₁ mCap₁ =>
          cases memberVal₂ with
          | mk mSerial₂ mVal₂ mCap₂ =>
            rw [ExeVal.sameValueUnfold] at sameMember
            cases mVal₁ <;> cases mVal₂ <;> try exact False.elim sameMember
            case onlyTypeDef.onlyTypeDef mTyp₁ mTyp₂ =>
              exact forall_congr' (λ nextStep => forall_congr' (λ nextStepStrict =>
                sameSyntaxSatisfaction sameMember sameVal))
            all_goals exact Iff.rfl
  | .TOnlyMember lower₁ upper₁ => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TOnlyMember lower₂ upper₂ =>
      have sameValSyntax := (ExeVal.sameValueUnfold leftVal rightVal).mp sameVal
      unfold ExeVal.canInhabit
      cases leftValCase : leftVal.value <;> cases rightValCase : rightVal.value <;>
        rw [leftValCase, rightValCase] at sameValSyntax <;>
        try exact False.elim sameValSyntax
      case onlyTypeDef.onlyTypeDef mTyp₁ mTyp₂ =>
        dsimp only [Pre.AST.sameSyntax] at sameValSyntax
        exact forall_congr' (λ elemVal => forall_congr' (λ subStep => forall_congr' (λ subStepStrict =>
          and_congr
            (imp_congr
              (sameSyntaxSatisfaction sameTyp.1 (ExeVal.sameValueReflexive elemVal))
              (sameSyntaxSatisfaction sameValSyntax (ExeVal.sameValueReflexive elemVal)))
            (imp_congr
              (sameSyntaxSatisfaction sameValSyntax (ExeVal.sameValueReflexive elemVal))
              (sameSyntaxSatisfaction sameTyp.2 (ExeVal.sameValueReflexive elemVal))))))
  | .TFn input₁ output₁ => by
    cases rightTyp <;> try exact False.elim sameTyp
    case TFn input₂ output₂ =>
      have functionBranch :
          (∀ argVal subStep,
            subStep ≤ step →
              argVal.canInhabit ⟨_, input₁, leftEnv⟩ subStep →
                (leftVal.apply argVal).isSafe
                  (ExeVal.canInhabit (Binded.instantiate output₁ leftEnv argVal)) subStep) ↔
          (∀ argVal subStep,
            subStep ≤ step →
              argVal.canInhabit ⟨_, input₂, rightEnv⟩ subStep →
                (rightVal.apply argVal).isSafe
                  (ExeVal.canInhabit (Binded.instantiate output₂ rightEnv argVal)) subStep) := by
        refine forall_congr' (λ argVal => forall_congr' (λ subStep => forall_congr' (λ subStepBounded => ?_)))
        refine imp_congr (sameSyntaxSatisfaction sameTyp.1 (ExeVal.sameValueReflexive argVal))
          (forall_congr' (λ callFuel => forall_congr' (λ callBudgetBounded => ?_)))
        rcases ExeVal.applySameValue sameVal (ExeVal.sameValueReflexive argVal) callFuel with
          ⟨leftOut, rightOut⟩ | ⟨leftStuck, rightStuck⟩ | ⟨leftResult, rightResult, leftEq, rightEq, sameResult⟩
        · rw [leftOut, rightOut]
        · rw [leftStuck, rightStuck]
        · rw [leftEq, rightEq]
          have positiveBudget : 1 ≤ 3 ^ callFuel := Nat.one_le_pow callFuel 3 (by decide)
          have sameOutput : Pre.AST.sameSyntax (output₁.apply .only) (output₂.apply .only) (λ _ => .only) id
              (λ source target =>
                ExeBindings.sameSlot (leftEnv.set (leftSerial + 1) argVal) (leftSerial + 1)
                  (rightEnv.set (rightSerial + 1) argVal) (rightSerial + 1) source.down target) := by
            obtain ⟨outFn₁⟩ := output₁
            exact Pre.AST.sameSyntaxTransitive
              (secondRelated := λ source target => source.down = target)
              (λ source _ target slotRel eqRel => by
                subst eqRel
                exact ExeBindings.sameSlotExtend (ExeVal.sameValueReflexive argVal) slotRel)
              sameTyp.2
              (Pre.AST.sameSyntaxReflexive (output₂.apply .only) (λ _ => rfl))
          exact sameSyntaxSatisfaction sameOutput sameResult
      have sameValSyntax := (ExeVal.sameValueUnfold leftVal rightVal).mp sameVal
      unfold ExeVal.canInhabit
      cases leftValCase : leftVal.value <;> cases rightValCase : rightVal.value <;>
        rw [leftValCase, rightValCase] at sameValSyntax <;>
        try exact False.elim sameValSyntax
      case fn.fn => exact functionBranch
      case fnPrimitive.fnPrimitive => exact functionBranch
termination_by (step, sizeOf leftTyp)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | (rcases Nat.lt_or_eq_of_le subStepBounded with subStepStrict | rfl
       · exact Prod.Lex.left _ _ subStepStrict
       · exact Prod.Lex.right _ (by decreasing_trivial))
    | exact Prod.Lex.right _ (by decreasing_trivial)

/-- Syntactic invariant preserved by subtyping that separates function supertypes from member and singleton types. -/
private def aboveFunction {serial} (typ : Typ serial) : Prop :=
  match typ with
  | .TTop
  | .TFn _ _
  | .TOnlySelection _
  | .TLater _ => True
  | .TAnd left right => aboveFunction left ∧ aboveFunction right
  | .TOr left right => aboveFunction left ∨ aboveFunction right
  | .TBot
  | .TLit
  | .TOnlyMember _ _
  | .TSingleton _ => False

/-- Declarative subtyping preserves `Typ.aboveFunction`, preventing unchecked function literals from subtyping member
or singleton types. -/
private theorem aboveFunctionPreserved {source : CompilerTyp} {target}
    (subtype : source ≤ target) (sourceAbove : source.value.aboveFunction) :
    target.value.aboveFunction := by
  refine (CompilerTyp.isSubtype.rec
    (motive_1 := λ curSource curTarget _ => curSource.value.aboveFunction → curTarget.value.aboveFunction)
    (motive_2 := λ _ _ _ => True)
    (motive_3 := λ _ _ _ _ => True)
    (motive_4 := λ _ _ _ => True)
    id
    (λ _ _ ihLeft ihRight => ihRight ∘ ihLeft)
    (λ _ => by simp only [Typ.aboveFunction])
    (λ above => by simp only [Typ.aboveFunction] at above)
    (λ above => by simp only [Typ.aboveFunction] at above; exact above.1)
    (λ above => by simp only [Typ.aboveFunction] at above; exact above.2)
    (λ _ _ ihLeft ihRight above => by simp only [Typ.aboveFunction]; exact ⟨ihLeft above, ihRight above⟩)
    (λ above => by simp only [Typ.aboveFunction]; exact .inl above)
    (λ above => by simp only [Typ.aboveFunction]; exact .inr above)
    (λ _ _ ihLeft ihRight above => by simp only [Typ.aboveFunction] at above; exact above.elim ihLeft ihRight)
    (λ _ _ _ _ above => by simp only [Typ.aboveFunction] at above)
    (λ above => by simp only [Typ.aboveFunction] at above; exact False.elim above.1)
    (λ _ _ _ _ _ => by simp only [Typ.aboveFunction])
    (λ _ _ _ => by simp only [Typ.aboveFunction])
    (λ _ _ _ => by simp only [Typ.aboveFunction])
    (λ _ _ above => by simp only [Typ.aboveFunction] at above)
    (λ _ _ _ _ _ _ _ => by simp only [Typ.aboveFunction])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    subtype) sourceAbove
  all_goals
    intros
    trivial

end Typ

namespace ExeTyp

/-- Runtime values related by `ExeVal.sameValue` satisfy the exact same semantic types. -/
private theorem sameValueIrrelevant (typ : ExeTyp) {leftVal : ExeVal} {rightVal step}
    (sameVal : leftVal.sameValue rightVal) :
    leftVal.canInhabit typ step ↔ rightVal.canInhabit typ step := by
  refine Typ.sameSyntaxSatisfaction
    (Pre.AST.sameSyntaxReflexive typ.value (λ index => ?_)) sameVal
  dsimp only [ExeBindings.sameSlot]
  cases index - typ.serial with
  | zero =>
    cases typ.captured index with
    | none => rfl
    | some entry => exact ExeVal.sameValueReflexive entry
  | succ _ => rfl

/-- Extending `env` at a binder slot strictly above `serial` leaves semantic satisfaction of `typ : Typ serial`
unchanged. -/
private theorem extensionIrrelevant {serial} (typ : Typ serial) (env : ExeBindings) {slot}
    (aboveSerial : serial < slot) (extra val : ExeVal) (step : Nat) :
    val.canInhabit ⟨_, typ, env.set slot extra⟩ step ↔
      val.canInhabit ⟨_, typ, env⟩ step := by
  refine Typ.sameSyntaxSatisfaction
    (Pre.AST.sameSyntaxReflexive typ (λ index => ?_)) (ExeVal.sameValueReflexive val)
  dsimp only [ExeBindings.sameSlot]
  cases diffCase : index - serial with
  | zero =>
    have indexBounded : index ≤ serial := by omega
    have slotDistinct : slot ≠ index := by omega
    change (match (if slot = index then some extra else env index), env index with
      | some leftEntry, some rightEntry => leftEntry.sameValue rightEntry
      | none, none => index = index
      | _, _ => False)
    simp only [slotDistinct, ↓reduceIte]
    cases env index with
    | none => trivial
    | some entry => exact ExeVal.sameValueReflexive entry
  | succ _ => rfl

end ExeTyp

namespace CompilerCtx

/-- Extending `env` at a binder slot strictly above `serial` preserves semantic context satisfaction up to `serial`. -/
private theorem extensionIrrelevant (ctx : CompilerCtx) (serial : Nat) (env : ExeBindings) {slot}
    (aboveSerial : serial < slot) (extra : ExeVal) (step : Nat) :
    ExeBindings.canInhabit ctx serial (env.set slot extra) step ↔
      env.canInhabit ctx serial step := by
  induction serial generalizing ctx with
  | zero =>
    cases ctx <;> exact Iff.rfl
  | succ prevSerial ihPrev =>
    cases ctx with
    | empty => exact Iff.rfl
    | set prevCtx key entry =>
      unfold ExeBindings.canInhabit
      refine ⟨λ ⟨keyEq, serialEq, capturedEq, prevHolds, val, lookupEq, valHolds⟩ => ?_,
        λ ⟨keyEq, serialEq, capturedEq, prevHolds, val, lookupEq, valHolds⟩ => ?_⟩
      · have slotDistinct : slot ≠ key := by omega
        change (if slot = key then some extra else env key) = some val at lookupEq
        simp only [slotDistinct, ↓reduceIte] at lookupEq
        have prevAbove : prevSerial < slot := by omega
        have prevRestored : env.canInhabit prevCtx prevSerial step := (ihPrev prevCtx prevAbove).mp prevHolds
        have entryAbove : entry.serial < slot := by omega
        have valRestored : val.canInhabit ⟨_, entry.value, env⟩ step :=
          (ExeTyp.extensionIrrelevant entry.value env entryAbove extra val step).mp valHolds
        exact ⟨keyEq, serialEq, capturedEq, prevRestored, val, lookupEq, valRestored⟩
      · have slotDistinct : slot ≠ key := by omega
        let extendedEnv : ExeBindings := env.set slot extra
        have extendedLookup : extendedEnv key = some val := by
          change (if slot = key then some extra else env key) = some val
          simpa only [slotDistinct, ↓reduceIte] using lookupEq
        have prevAbove : prevSerial < slot := by omega
        have prevExtended : extendedEnv.canInhabit prevCtx prevSerial step := (ihPrev prevCtx prevAbove).mpr prevHolds
        have entryAbove : entry.serial < slot := by omega
        have valExtended : val.canInhabit ⟨_, entry.value, extendedEnv⟩ step :=
          (ExeTyp.extensionIrrelevant entry.value env entryAbove extra val step).mpr valHolds
        exact ⟨keyEq, serialEq, capturedEq, prevExtended, val, extendedLookup, valExtended⟩

section

variable {serial ctx} {env : ExeBindings} {step}

/-- Extending a satisfied typing context `ctx` at `serial + 1` with `input` and binding `argumentValue` satisfying
`input` yields a satisfied extended context. -/
private theorem extendSatisfied {input : Typ serial} {argumentValue}
    (ctxHolds : env.canInhabit ctx serial step)
    (argHolds : argumentValue.canInhabit ⟨_, input, env⟩ step) :
    ExeBindings.canInhabit (ctx.extend input) (serial + 1)
      (env.set (serial + 1) argumentValue) step := by
  unfold NatBindings.extend ExeBindings.canInhabit
  refine ⟨rfl, rfl, rfl,
    (extensionIrrelevant ctx serial env (Nat.lt_succ_self serial) argumentValue step).mpr ctxHolds,
    argumentValue, ?_,
    (ExeTyp.extensionIrrelevant input env (Nat.lt_succ_self serial) argumentValue argumentValue step).mpr argHolds⟩
  change (if serial + 1 = serial + 1 then some argumentValue else env (serial + 1)) = some argumentValue
  simp only [↓reduceIte]

/-- Looking up a lexical entry in a satisfied typing context and weakening its stored type produces a matching runtime
binding in `env`. -/
private theorem lookupSatisfied {dstSerial slot entry} {target : Typ dstSerial}
    (ctxHolds : env.canInhabit ctx serial step)
    (found : ctx slot = some entry) (weakens : entry.value.weakensTo target) :
    ∃ val,
      env slot = some val ∧ val.canInhabit ⟨_, target, env⟩ step := by
  induction serial generalizing ctx with
  | zero =>
    cases ctx with
    | empty => cases found
    | set _ _ _ => exact False.elim ctxHolds
  | succ prevSerial ihPrev =>
    cases ctx with
    | empty => exact False.elim ctxHolds
    | set prevCtx key topEntry =>
      obtain ⟨_, _, _, prevHolds, topVal, topLookup, topValHolds⟩ := ctxHolds
      change (if key = slot then some topEntry else prevCtx slot) = some entry at found
      by_cases sameKey : key = slot
      · simp only [sameKey, ↓reduceIte] at found
        injection found with entryEq
        subst entryEq sameKey
        exact ⟨topVal, topLookup, (weakens.2 env topVal step).mp topValHolds⟩
      · simp only [sameKey, ↓reduceIte] at found
        exact ihPrev prevHolds found

end

end CompilerCtx

namespace CompilerTyp

/-- Semantic subtyping is reflexive on every compiler type[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Refl` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeReflexive (typ : CompilerTyp) : typ.isSemanticSubtype typ :=
  ⟨rfl, rfl, λ _ _ _ _ => id⟩

/-- Semantic subtyping is transitive across shared typing contexts[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Trans` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeTransitive {source : CompilerTyp} {middle target}
    (left : source.isSemanticSubtype middle) (right : middle.isSemanticSubtype target) :
    source.isSemanticSubtype target := by
  refine ⟨left.1.trans right.1, left.2.1.trans right.2.1, λ env step ctxHolds val sourceHolds => ?_⟩
  have middleHolds := left.2.2 env step ctxHolds val sourceHolds
  have middleCtx : env.canInhabit middle.captured middle.serial step := by
    simpa only [← left.1, ← left.2.1] using ctxHolds
  exact right.2.2 env step middleCtx val middleHolds

/-- Semantic compatibility of intersection introduction (`CompilerTyp.isSubtype.andIntroduction`)[^dot-iris].

[^dot-iris]: Corresponds to `sStp_And` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeAndIntroduction {source : CompilerTyp} {typ₁ typ₂}
    (leftSound : source.isSemanticSubtype { source with value := typ₁ })
    (rightSound : source.isSemanticSubtype { source with value := typ₂ }) :
    source.isSemanticSubtype { source with value := .TAnd typ₁ typ₂ } :=
  ⟨rfl, rfl, λ env step ctxHolds val sourceHolds => by
    unfold ExeVal.canInhabit
    exact ⟨leftSound.2.2 env step ctxHolds val sourceHolds,
      rightSound.2.2 env step ctxHolds val sourceHolds⟩⟩

/-- Semantic compatibility of union elimination (`CompilerTyp.isSubtype.orElimination`)[^dot-iris].

[^dot-iris]: Corresponds to `sOr_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeOrElimination {target typ₁ typ₂}
    (leftSound : isSemanticSubtype { target with value := typ₁ } target)
    (rightSound : isSemanticSubtype { target with value := typ₂ } target) :
    isSemanticSubtype { target with value := .TOr typ₁ typ₂ } target :=
  ⟨rfl, rfl, λ env step ctxHolds val orHolds => by
    unfold ExeVal.canInhabit at orHolds
    exact orHolds.elim
      (leftSound.2.2 env step ctxHolds val)
      (rightSound.2.2 env step ctxHolds val)⟩

section

variable {serial ctx}

/-- Semantic compatibility of type-member bounds narrowing (`CompilerTyp.isSubtype.member`)[^dot-iris].

[^dot-iris]: Corresponds to `sTyp_Stp_Typ` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeMember {lower₁ lower₂ upper₁ upper₂}
    (lowerSound : isSemanticSubtype ⟨serial, lower₂, ctx⟩ ⟨serial, lower₁, ctx⟩)
    (upperSound : isSemanticSubtype ⟨serial, upper₁, ctx⟩ ⟨serial, upper₂, ctx⟩) :
    isSemanticSubtype ⟨serial, .TOnlyMember lower₁ upper₁, ctx⟩ ⟨serial, .TOnlyMember lower₂ upper₂, ctx⟩ := by
  refine ⟨rfl, rfl, λ env step ctxHolds val memberHolds => ?_⟩
  unfold ExeVal.canInhabit at memberHolds ⊢
  revert memberHolds
  cases val.value with
  | onlyTypeDef _ =>
    intro memberHolds elemVal subStep subStepStrict
    obtain ⟨lowerToExact, exactToUpper⟩ := memberHolds elemVal subStep subStepStrict
    have ctxAtSub := (env.canInhabitSiProp ctx serial).closed ctxHolds (Nat.le_of_lt subStepStrict)
    exact ⟨λ lower₂Holds => lowerToExact (lowerSound.2.2 env subStep ctxAtSub elemVal lower₂Holds),
      λ exactHolds => upperSound.2.2 env subStep ctxAtSub elemVal (exactToUpper exactHolds)⟩
  | _ => exact id

/-- Semantic compatibility of member-intersection bound tightening (`CompilerTyp.isSubtype.tighten`)[^dot-iris].

[^dot-iris]: Generalizes `sAnd_Typ_Stp_Distr` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeTighten {lower₁ upper₁ lower₂ upper₂} :
    isSemanticSubtype ⟨serial, .TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂), ctx⟩
      ⟨serial, .TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂), ctx⟩ := by
  refine ⟨rfl, rfl, λ _ _ _ val bothMembers => ?_⟩
  unfold ExeVal.canInhabit at bothMembers
  obtain ⟨firstMember, secondMember⟩ := bothMembers
  unfold ExeVal.canInhabit at firstMember secondMember ⊢
  revert firstMember secondMember
  cases val.value with
  | onlyTypeDef _ =>
    intro firstMember secondMember elemVal subStep subStepStrict
    obtain ⟨lower₁ToExact, exactToUpper₁⟩ := firstMember elemVal subStep subStepStrict
    obtain ⟨lower₂ToExact, exactToUpper₂⟩ := secondMember elemVal subStep subStepStrict
    refine ⟨λ unionHolds => ?_, λ exactHolds => ?_⟩
    · unfold ExeVal.canInhabit at unionHolds
      exact unionHolds.elim lower₁ToExact lower₂ToExact
    · unfold ExeVal.canInhabit
      exact ⟨exactToUpper₁ exactHolds, exactToUpper₂ exactHolds⟩
  | _ => exact λ impossible _ => impossible

/-- Semantic compatibility of dependent function subtyping (`CompilerTyp.isSubtype.function`)[^dot-iris].

[^dot-iris]: Corresponds to `sAll_Stp_All` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeFunction {input₁ input₂ output₁ output₂}
    (domainSound : isSemanticSubtype ⟨serial, input₂, ctx⟩ ⟨serial, input₁, ctx⟩)
    (codomainSound : isSemanticSubtype ⟨serial + 1, output₁.apply .only, ctx.extend input₂⟩
      ⟨serial + 1, output₂.apply .only, ctx.extend input₂⟩) :
    isSemanticSubtype ⟨serial, .TFn input₁ output₁, ctx⟩ ⟨serial, .TFn input₂ output₂, ctx⟩ := by
  refine ⟨rfl, rfl, λ env step ctxHolds val fnHolds => ?_⟩
  have transferFn :
      (∀ argVal subStep,
        subStep ≤ step →
          argVal.canInhabit ⟨_, input₁, env⟩ subStep →
            (val.apply argVal).isSafe
              (ExeVal.canInhabit (Binded.instantiate output₁ env argVal)) subStep) →
      (∀ argVal subStep,
        subStep ≤ step →
          argVal.canInhabit ⟨_, input₂, env⟩ subStep →
            (val.apply argVal).isSafe
              (ExeVal.canInhabit (Binded.instantiate output₂ env argVal)) subStep) := by
    intro fnAtStep argVal callStep callBounded input₂Holds
    have ctxAtCall := (env.canInhabitSiProp ctx serial).closed ctxHolds callBounded
    have input₁Holds := domainSound.2.2 env callStep ctxAtCall argVal input₂Holds
    have extendedCtx := CompilerCtx.extendSatisfied ctxAtCall input₂Holds
    have safeOut₁ := fnAtStep argVal callStep callBounded input₁Holds
    refine isSafeMonotone safeOut₁ (λ resultValue remStep remStrict out₁Holds => ?_)
    let extendedEnv : ExeBindings := env.set (serial + 1) argVal
    have extendedAtRem := (extendedEnv.canInhabitSiProp (ctx.extend input₂) (serial + 1)).closed extendedCtx
      (Nat.le_of_lt remStrict)
    exact codomainSound.2.2 extendedEnv remStep extendedAtRem resultValue out₁Holds
  unfold ExeVal.canInhabit at fnHolds ⊢
  revert fnHolds
  cases val.value <;> first | exact transferFn | exact id

end

end CompilerTyp

namespace Pure

/-- Semantic pure-path typing judgment: under every runtime environment satisfying `typ.captured`, `path` evaluates in
zero steps to a value satisfying `typ`[^dot-iris].

[^dot-iris]: Corresponds to semantic path typing `iptp` (`Γ ⊨ₚ p : T , 0`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/lr/unary_lr.v`). -/
private def isSemanticallyTyped {serial} (path : Pure serial) (typ : CompilerTyp) : Prop :=
  typ.serial = serial ∧
    ∀ env step,
      env.canInhabit typ.captured serial step →
        ∃ val,
          path.evaluate env = some val ∧ val.canInhabit ⟨_, typ.value, env⟩ step

/-- Disjunctive semantic invariant for `Pure.isTyped`: either `path` is already semantically typed at `typ`, or `path`
is a syntactic function literal whose declared function type subtypes `typ` both syntactically and semantically. -/
private def isDisjunctivelyTyped {serial} (path : Pure serial) (typ : CompilerTyp) : Prop :=
  typ.serial = serial ∧
    (path.isSemanticallyTyped typ ∨
      ∃ (input : Typ serial) (output : Binded serial .typ) (body : Binded serial .trm),
        path = .val (.fn input output body) ∧
          ⟨serial, .TFn input output, typ.captured⟩ ≤ typ ∧
          CompilerTyp.isSemanticSubtype ⟨serial, .TFn input output, typ.captured⟩ typ)

section

variable {serial} {path : Pure serial}

/-- Every semantically well-typed pure expression is semantically well-typed when lifted to a term[^dot-iris].

[^dot-iris]: Corresponds to `suT_Path` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/sem_unstamped_typing.v`). -/
private theorem isSemanticallyTypedToTerm {typ}
    (pureTyped : path.isSemanticallyTyped typ) :
    Trm.isSemanticallyTyped (.pure path) typ := by
  refine ⟨pureTyped.1, λ env step ctxHolds fuel _ => ?_⟩
  obtain ⟨val, evalEq, valHolds⟩ := pureTyped.2 env step ctxHolds
  cases fuel with
  | zero =>
    simp only [Trm.evaluate]
  | succ rest =>
    simp only [Trm.evaluate, evalEq]
    exact (val.canInhabitSiProp ⟨_, typ.value, env⟩).closed valHolds (Nat.sub_le step (3 ^ (rest + 1)))

/-- Semantic subtyping transports semantic pure-path typing to the supertype[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
private theorem isSemanticallyTypedSubsumption {source target}
    (pureTyped : path.isSemanticallyTyped source) (subtype : source.isSemanticSubtype target) :
    path.isSemanticallyTyped target := by
  have targetSerial : target.serial = serial := subtype.1.symm.trans pureTyped.1
  refine ⟨targetSerial, λ env step ctxHolds => ?_⟩
  have sourceCtxHolds : env.canInhabit source.captured serial step := by
    simpa only [subtype.2.1] using ctxHolds
  obtain ⟨val, evalEq, valHolds⟩ := pureTyped.2 env step sourceCtxHolds
  have sourceCtxAtSerial : env.canInhabit source.captured source.serial step := by
    simpa only [pureTyped.1] using sourceCtxHolds
  exact ⟨val, evalEq, subtype.2.2 env step sourceCtxAtSerial val valHolds⟩

/-- Discharging the body-typing check obligation upgrades `Pure.isDisjunctivelyTyped` to full
`Pure.isSemanticallyTyped`[^dot-iris].

[^dot-iris]: Function-body discharge corresponds to `sT_All_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem resolveDisjunctive {typ}
    (disjunctive : path.isDisjunctivelyTyped typ)
    (checkBody : ∀ {input output body},
      path = .val (.fn input output body) →
        Trm.isSemanticallyTyped (body.apply .only)
          ⟨serial + 1, output.apply .only, typ.captured.extend input⟩) :
    path.isSemanticallyTyped typ := by
  rcases disjunctive with ⟨_, pureTyped | ⟨input, output, body, fnEq, _, fnSubtype⟩⟩
  · exact pureTyped
  · have bodySound := checkBody fnEq
    subst fnEq
    have fnPureTyped : Pure.isSemanticallyTyped (.val (.fn input output body))
        ⟨serial, .TFn input output, typ.captured⟩ := by
      refine ⟨rfl, λ env step ctxHolds => ⟨⟨serial, .fn input output body, env⟩, rfl, ?_⟩⟩
      unfold ExeVal.canInhabit
      intro argVal subStep subStepBounded inputHolds
      have ctxAtSub := (env.canInhabitSiProp typ.captured serial).closed ctxHolds subStepBounded
      have extendedCtx := CompilerCtx.extendSatisfied ctxAtSub inputHolds
      have applyEq :
          ExeVal.apply ⟨serial, .fn input output body, env⟩ argVal =
            Trm.evaluate (body.apply .only) (env.set (serial + 1) argVal) :=
        funext (λ _ => by simp only [ExeVal.apply])
      rw [applyEq]
      exact bodySound.2 (env.set (serial + 1) argVal) subStep extendedCtx
    exact isSemanticallyTypedSubsumption fnPureTyped fnSubtype

/-- Eliminates the unchecked-function branch of `Pure.isDisjunctivelyTyped` whenever `typ.value` cannot lie above a
function type in the declarative subtyping order. -/
private theorem resolveBelowFunction {typ}
    (disjunctive : path.isDisjunctivelyTyped typ)
    (notAbove : ¬ typ.value.aboveFunction) :
    path.isSemanticallyTyped typ := by
  rcases disjunctive with ⟨_, pureTyped | ⟨input, output, _, _, fnSub, _⟩⟩
  · exact pureTyped
  · have fnAbove : Typ.aboveFunction (.TFn input output) := by simp only [Typ.aboveFunction]
    exact absurd (Typ.aboveFunctionPreserved fnSub fnAbove) notAbove

/-- Semantic compatibility of lexical variable path lookup (`Pure.isTyped.variable`)[^dot-iris].

[^dot-iris]: Corresponds to `sP_Var` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem isDisjunctivelyTypedVariable {typ}
    (hasVariable : typ.hasVariable path) :
    path.isDisjunctivelyTyped typ := by
  obtain ⟨typSerial, varMatch⟩ := hasVariable
  refine ⟨typSerial, .inl ⟨typSerial, λ env _ ctxHolds => ?_⟩⟩
  cases path with
  | val _ => exact False.elim varMatch
  | ref _ _ =>
    obtain ⟨entry, found, weakens⟩ := varMatch
    exact CompilerCtx.lookupSatisfied ctxHolds found weakens

/-- Semantic compatibility of singleton path introduction (`Pure.isTyped.singleton`). -/
private theorem isDisjunctivelyTypedSingleton {typ}
    (pureChecked : path.isSemanticallyTyped typ) :
    path.isDisjunctivelyTyped ⟨serial, .TSingleton path, typ.captured⟩ := by
  refine ⟨rfl, .inl ⟨rfl, λ env step ctxHolds => ?_⟩⟩
  obtain ⟨val, evalEq, _⟩ := pureChecked.2 env step ctxHolds
  refine ⟨val, evalEq, ?_⟩
  unfold ExeVal.canInhabit
  rw [evalEq]
  exact ExeVal.sameValueReflexive val

/-- Semantic compatibility of pure-path subsumption (`Pure.isTyped.subsumption`)[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
private theorem isDisjunctivelyTypedSubsumption {source target}
    (baseDisjunctive : path.isDisjunctivelyTyped source) (subtype : source ≤ target)
    (subtypeSound : source.isSemanticSubtype target) :
    path.isDisjunctivelyTyped target := by
  rcases baseDisjunctive with ⟨baseSerial, pureBase | ⟨input, output, body, fnEq, synSub, semSub⟩⟩
  · exact ⟨subtypeSound.1.symm.trans baseSerial, .inl (isSemanticallyTypedSubsumption pureBase subtypeSound)⟩
  · have targetSerial : target.serial = serial := subtypeSound.1.symm.trans baseSerial
    have sameCaptured : source.captured = target.captured := subtypeSound.2.1
    rw [sameCaptured] at synSub semSub
    exact ⟨targetSerial, .inr ⟨input, output, body, fnEq, .transitive synSub subtype,
      CompilerTyp.isSemanticSubtypeTransitive semSub subtypeSound⟩⟩

end

section

variable {serial ctx}

/-- Semantic typing of primitive function callbacks `Val.fnPrimitive` under
`Binded.isSatisfiedByPrimitive`[^dot-iris].

[^dot-iris]: Analogous to `un_op_semtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
private theorem primitiveFunctionSoundness {output : Binded serial .typ} {operation}
    (sound : output.isSatisfiedByPrimitive ctx operation) :
    isSemanticallyTyped (.val (.fnPrimitive output operation)) ⟨serial, .TFn .TLit output, ctx⟩ := by
  refine ⟨rfl, λ env step ctxHolds => ⟨⟨serial, .fnPrimitive output operation, env⟩, rfl, ?_⟩⟩
  unfold ExeVal.canInhabit
  intro argVal subStep subStepBounded litHolds
  cases argVal with
  | mk argSerial argInner argCap =>
    unfold ExeVal.canInhabit at litHolds
    cases argInner <;> try exact False.elim litHolds
    case lit repr =>
      intro callFuel _
      simp only [ExeVal.apply]
      have ctxAtRem := (env.canInhabitSiProp ctx serial).closed ctxHolds
        (Nat.le_trans (Nat.sub_le subStep (3 ^ callFuel)) subStepBounded)
      exact sound env argSerial argCap repr (subStep - 3 ^ callFuel) ctxAtRem

/-- Semantic compatibility of exact type-member definition typing (`Pure.isTyped.onlyTypeDefinition`)[^dot-iris].

[^dot-iris]: Analogous to `sD_Typ_Abs` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/defs_lr.v`). -/
private theorem isDisjunctivelyTypedOnlyTypeDefinition {memberTyp} :
    isDisjunctivelyTyped (.val (.onlyTypeDef memberTyp)) ⟨serial, .TOnlyMember memberTyp memberTyp, ctx⟩ :=
  ⟨rfl, .inl ⟨rfl, λ env _ _ => ⟨⟨serial, .onlyTypeDef memberTyp, env⟩, rfl, by
    unfold ExeVal.canInhabit
    exact λ _ _ _ => ⟨id, id⟩⟩⟩⟩

end

end Pure

namespace CompilerTyp

section

variable {serial lower upper ctx}

/-- Semantic compatibility of lower-bound selection subtyping (`CompilerTyp.isSubtype.selectionLower`)[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Sel` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeSelectionLower {path : Pure serial}
    (pathDisjunctive : path.isDisjunctivelyTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
    isSemanticSubtype ⟨serial, lower, ctx⟩ ⟨serial, .TOnlySelection path, ctx⟩ := by
  have pureMember := Pure.resolveBelowFunction pathDisjunctive
    (by simp only [Typ.aboveFunction]; exact False.elim)
  refine ⟨rfl, rfl, λ env step ctxHolds val lowerHolds => ?_⟩
  obtain ⟨memberVal, evalEq, memberHolds⟩ := pureMember.2 env step ctxHolds
  cases memberVal with
  | mk mSerial mVal mCap =>
    unfold ExeVal.canInhabit at memberHolds
    cases mVal <;> try exact False.elim memberHolds
    case onlyTypeDef exactTyp =>
      unfold ExeVal.canInhabit
      rw [evalEq]
      intro nextStep nextStepStrict
      have lowerAtNext := (val.canInhabitSiProp ⟨_, lower, env⟩).closed lowerHolds (Nat.le_of_lt nextStepStrict)
      exact (memberHolds val nextStep nextStepStrict).1 lowerAtNext

/-- Semantic compatibility of guarded upper-bound selection subtyping
(`CompilerTyp.isSubtype.selectionUpper`)[^dot-iris].

[^dot-iris]: Corresponds to `sSel_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
private theorem isSemanticSubtypeSelectionUpper {path : Pure serial}
    (pathDisjunctive : path.isDisjunctivelyTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
    isSemanticSubtype ⟨serial, .TOnlySelection path, ctx⟩ ⟨serial, .TLater upper, ctx⟩ := by
  have pureMember := Pure.resolveBelowFunction pathDisjunctive
    (by simp only [Typ.aboveFunction]; exact False.elim)
  refine ⟨rfl, rfl, λ env step ctxHolds val selHolds => ?_⟩
  obtain ⟨memberVal, evalEq, memberHolds⟩ := pureMember.2 env step ctxHolds
  cases memberVal with
  | mk mSerial mVal mCap =>
    unfold ExeVal.canInhabit at memberHolds
    cases mVal <;> try exact False.elim memberHolds
    case onlyTypeDef exactTyp =>
      unfold ExeVal.canInhabit at selHolds ⊢
      rw [evalEq] at selHolds
      exact λ nextStep nextStepStrict =>
        (memberHolds val nextStep nextStepStrict).2 (selHolds nextStep nextStepStrict)

/-- Semantic compatibility of singleton-aliased type selection (`CompilerTyp.isSubtype.selectionAlias`). -/
private theorem isSemanticSubtypeSelectionAlias {firstPath secondPath anchorPath : Pure serial}
    (anchorPure : anchorPath.isSemanticallyTyped ⟨serial, .TOnlyMember lower upper, ctx⟩)
    (leftDisjunctive : firstPath.isDisjunctivelyTyped ⟨serial, .TSingleton anchorPath, ctx⟩)
    (rightDisjunctive : secondPath.isDisjunctivelyTyped ⟨serial, .TSingleton anchorPath, ctx⟩) :
    isSemanticSubtype ⟨serial, .TOnlySelection firstPath, ctx⟩ ⟨serial, .TOnlySelection secondPath, ctx⟩ := by
  have leftPure := Pure.resolveBelowFunction leftDisjunctive
    (by simp only [Typ.aboveFunction]; exact False.elim)
  have rightPure := Pure.resolveBelowFunction rightDisjunctive
    (by simp only [Typ.aboveFunction]; exact False.elim)
  refine ⟨rfl, rfl, λ env step ctxHolds val firstSelHolds => ?_⟩
  obtain ⟨anchorVal, anchorEval, anchorHolds⟩ := anchorPure.2 env step ctxHolds
  obtain ⟨firstVal, firstEval, firstSat⟩ := leftPure.2 env step ctxHolds
  obtain ⟨secondVal, secondEval, secondSat⟩ := rightPure.2 env step ctxHolds
  have sameAnchorFirst : anchorVal.sameValue firstVal := by
    unfold ExeVal.canInhabit at firstSat
    rwa [anchorEval] at firstSat
  have sameAnchorSecond : anchorVal.sameValue secondVal := by
    unfold ExeVal.canInhabit at secondSat
    rwa [anchorEval] at secondSat
  have sameFirstSecond : firstVal.sameValue secondVal :=
    ExeVal.sameValueTransitive (ExeVal.sameValueSymmetric sameAnchorFirst) sameAnchorSecond
  cases firstVal with
  | mk serial₁ val₁ cap₁ =>
    cases secondVal with
    | mk serial₂ val₂ cap₂ =>
      cases anchorVal with
      | mk mSerial mVal mCap =>
        unfold ExeVal.canInhabit at anchorHolds
        cases mVal <;> try exact False.elim anchorHolds
        case onlyTypeDef mTyp =>
          have syntaxAnchorFirst := (ExeVal.sameValueUnfold _ _).mp sameAnchorFirst
          have syntaxFirstSecond := (ExeVal.sameValueUnfold _ _).mp sameFirstSecond
          cases val₁ <;> try exact False.elim syntaxAnchorFirst
          case onlyTypeDef mTyp₁ =>
            cases val₂ <;> try exact False.elim syntaxFirstSecond
            case onlyTypeDef mTyp₂ =>
              unfold ExeVal.canInhabit at firstSelHolds ⊢
              rw [firstEval] at firstSelHolds
              rw [secondEval]
              exact λ nextStep nextStepStrict =>
                (Typ.sameSyntaxSatisfaction syntaxFirstSecond (ExeVal.sameValueReflexive val)).mp
                  (firstSelHolds nextStep nextStepStrict)

end

/-- Semantic compatibility of singleton elimination subtyping (`CompilerTyp.isSubtype.singleton`). -/
private theorem isSemanticSubtypeSingleton {serial} {path : Pure serial} {targetTyp}
    (pureTarget : path.isSemanticallyTyped targetTyp) :
    isSemanticSubtype ⟨serial, .TSingleton path, targetTyp.captured⟩ targetTyp := by
  refine ⟨pureTarget.1.symm, rfl, λ env step ctxHolds val singletonHolds => ?_⟩
  obtain ⟨expected, evalEq, expectedHolds⟩ := pureTarget.2 env step ctxHolds
  unfold ExeVal.canInhabit at singletonHolds
  rw [evalEq] at singletonHolds
  exact (ExeTyp.sameValueIrrelevant ⟨_, targetTyp.value, env⟩ singletonHolds).mp expectedHolds

/-- Semantic call-site typing judgment: under every runtime environment satisfying `result.captured` and for every
callee value satisfying `callee`, evaluating `argument` and invoking that callee on the resulting argument value are
both safe and produce a value satisfying `result`. -/
private def hasSemanticCallResult {serial} (callee : CompilerTyp) (argument : Trm serial)
    (result : CompilerTyp) : Prop :=
  callee.serial = serial ∧ result.serial = serial ∧ callee.captured = result.captured ∧
    ∀ env step,
      env.canInhabit result.captured serial step →
        ∀ fnVal : ExeVal,
          fnVal.canInhabit ⟨_, callee.value, env⟩ step →
            (argument.evaluate env).isSafe (λ argVal remStep =>
              (fnVal.apply argVal).isSafe (ExeVal.canInhabit ⟨_, result.value, env⟩) remStep) step

/-- Invoking a runtime value satisfying `.TFn input output` on an argument satisfying `input` at any step `remStep` is
operationally safe for `output.instantiate env argVal`, and therefore for any weaker postcondition `post`. -/
private theorem invokeSemanticFunction {serial} {input : Typ serial} {output env} {fnVal : ExeVal} {argVal post remStep}
    (fnHolds : fnVal.canInhabit ⟨_, .TFn input output, env⟩ remStep)
    (argHolds : argVal.canInhabit ⟨_, input, env⟩ remStep)
    (postImplication : ∀ resultValue finalStep,
      finalStep < remStep →
        resultValue.canInhabit (Binded.instantiate output env argVal) finalStep →
        post resultValue finalStep) :
    (fnVal.apply argVal).isSafe post remStep := by
  have safeDirect : (fnVal.apply argVal).isSafe (ExeVal.canInhabit (Binded.instantiate output env argVal)) remStep := by
    unfold ExeVal.canInhabit at fnHolds
    revert fnHolds
    cases fnVal.value <;> first
      | exact λ fnSpec => fnSpec argVal remStep (Nat.le_refl remStep) argHolds
      | exact False.elim
  exact isSafeMonotone safeDirect postImplication

section

variable {serial input} {output : Binded serial .typ} {ctx}

/-- Semantic compatibility of dependent call instantiation on a pure argument
(`CompilerTyp.hasCallResult.pure`)[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_E_p` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
private theorem hasSemanticCallResultPure {argumentPath : Pure serial} {resultTyp}
    (argPure : argumentPath.isSemanticallyTyped ⟨serial, input, ctx⟩)
    (instantiates : output.instantiatesTo argumentPath resultTyp) :
    hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ (.pure argumentPath) ⟨serial, resultTyp, ctx⟩ := by
  refine ⟨rfl, rfl, rfl, λ env step ctxHolds fnVal fnHolds => ?_⟩
  obtain ⟨argVal, evalEq, argHolds⟩ := argPure.2 env step ctxHolds
  intro argFuel _
  cases argFuel with
  | zero =>
    simp only [Trm.evaluate]
  | succ argRest =>
    simp only [Trm.evaluate, evalEq]
    have remBounded : step - 3 ^ (argRest + 1) ≤ step := Nat.sub_le step (3 ^ (argRest + 1))
    exact invokeSemanticFunction
      ((fnVal.canInhabitSiProp ⟨_, .TFn input output, env⟩).closed fnHolds remBounded)
      ((argVal.canInhabitSiProp ⟨_, input, env⟩).closed argHolds remBounded)
      (λ resultValue finalStep _ instHolds => (instantiates env argVal evalEq resultValue finalStep).mp instHolds)

/-- Semantic compatibility of dependent call avoidance on a computed argument
(`CompilerTyp.hasCallResult.avoid`)[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem hasSemanticCallResultAvoid {argumentTerm : Trm serial} {argumentTyp resultTyp wide}
    (argSound : argumentTerm.isSemanticallyTyped ⟨serial, argumentTyp, ctx⟩)
    (domainSound : isSemanticSubtype ⟨serial, argumentTyp, ctx⟩ ⟨serial, input, ctx⟩)
    (widenedSound : isSemanticSubtype ⟨serial + 1, output.apply .only, ctx.extend argumentTyp⟩
      ⟨serial + 1, wide, ctx.extend argumentTyp⟩)
    (fresh : resultTyp.weakensTo wide) :
    hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ argumentTerm ⟨serial, resultTyp, ctx⟩ := by
  refine ⟨rfl, rfl, rfl, λ env step ctxHolds fnVal fnHolds => ?_⟩
  have argSafe := argSound.2 env step ctxHolds
  refine isSafeMonotone argSafe (λ argVal remStep remStrict argTypHolds => ?_)
  have remBounded : remStep ≤ step := Nat.le_of_lt remStrict
  have ctxAtRem := (env.canInhabitSiProp ctx serial).closed ctxHolds remBounded
  have inputHolds := domainSound.2.2 env remStep ctxAtRem argVal argTypHolds
  have extendedCtx := CompilerCtx.extendSatisfied ctxAtRem argTypHolds
  refine invokeSemanticFunction
    ((fnVal.canInhabitSiProp ⟨_, .TFn input output, env⟩).closed fnHolds remBounded)
    inputHolds
    (λ resultValue finalStep finalStrict outHolds => ?_)
  let extendedEnv : ExeBindings := env.set (serial + 1) argVal
  have extendedAtFinal := (extendedEnv.canInhabitSiProp (ctx.extend argumentTyp) (serial + 1)).closed extendedCtx
    (Nat.le_of_lt finalStrict)
  have wideHolds := widenedSound.2.2 extendedEnv finalStep extendedAtFinal resultValue outHolds
  have resultExtended := (fresh.2 extendedEnv resultValue finalStep).mpr wideHolds
  exact (ExeTyp.extensionIrrelevant resultTyp env (Nat.lt_succ_self serial) argVal resultValue finalStep).mp
    resultExtended

end

section

variable {serial} {argument : Trm serial}

/-- Semantic compatibility of callee contravariance on call results (`CompilerTyp.hasCallResult.subsumption`). -/
private theorem hasSemanticCallResultSubsumption {source : CompilerTyp} {target result}
    (subSound : source.isSemanticSubtype target)
    (callSound : target.hasSemanticCallResult argument result) :
    source.hasSemanticCallResult argument result := by
  refine ⟨subSound.1.trans callSound.1, callSound.2.1, subSound.2.1.trans callSound.2.2.1,
    λ env step ctxHolds fnVal sourceHolds => ?_⟩
  have sourceCtx : env.canInhabit source.captured source.serial step := by
    simpa only [subSound.1.trans callSound.1, subSound.2.1.trans callSound.2.2.1] using ctxHolds
  have targetHolds := subSound.2.2 env step sourceCtx fnVal sourceHolds
  exact callSound.2.2.2 env step ctxHolds fnVal targetHolds

/-- Semantic compatibility of overloaded intersection call results (`CompilerTyp.hasCallResult.and`). -/
private theorem hasSemanticCallResultAnd {typ₁ typ₂ result₁ result₂ ctx}
    (leftSound : hasSemanticCallResult ⟨serial, typ₁, ctx⟩ argument ⟨serial, result₁, ctx⟩)
    (rightSound : hasSemanticCallResult ⟨serial, typ₂, ctx⟩ argument ⟨serial, result₂, ctx⟩) :
    hasSemanticCallResult ⟨serial, .TAnd typ₁ typ₂, ctx⟩ argument ⟨serial, .TAnd result₁ result₂, ctx⟩ := by
  refine ⟨rfl, rfl, rfl, λ env step ctxHolds fnVal bothFn => ?_⟩
  unfold ExeVal.canInhabit at bothFn
  have leftSafe := leftSound.2.2.2 env step ctxHolds fnVal bothFn.1
  have rightSafe := rightSound.2.2.2 env step ctxHolds fnVal bothFn.2
  exact isSafeMonotone (isSafeConjunction leftSafe rightSafe) (λ _ _ _ bothApply =>
    isSafeMonotone (isSafeConjunction bothApply.1 bothApply.2) (λ _ _ _ bothRes => by
      unfold ExeVal.canInhabit
      exact bothRes))

/-- Semantic compatibility of union call dispatch (`CompilerTyp.hasCallResult.or`). -/
private theorem hasSemanticCallResultOr {typ₁ typ₂ result₁ result₂ ctx}
    (leftSound : hasSemanticCallResult ⟨serial, typ₁, ctx⟩ argument ⟨serial, result₁, ctx⟩)
    (rightSound : hasSemanticCallResult ⟨serial, typ₂, ctx⟩ argument ⟨serial, result₂, ctx⟩) :
    hasSemanticCallResult ⟨serial, .TOr typ₁ typ₂, ctx⟩ argument ⟨serial, .TOr result₁ result₂, ctx⟩ := by
  refine ⟨rfl, rfl, rfl, λ env step ctxHolds fnVal eitherFn => ?_⟩
  unfold ExeVal.canInhabit at eitherFn
  rcases eitherFn with leftFn | rightFn
  · have leftSafe := leftSound.2.2.2 env step ctxHolds fnVal leftFn
    exact isSafeMonotone leftSafe (λ _ _ _ applyLeft =>
      isSafeMonotone applyLeft (λ _ _ _ resLeft => by
        unfold ExeVal.canInhabit
        exact .inl resLeft))
  · have rightSafe := rightSound.2.2.2 env step ctxHolds fnVal rightFn
    exact isSafeMonotone rightSafe (λ _ _ _ applyRight =>
      isSafeMonotone applyRight (λ _ _ _ resRight => by
        unfold ExeVal.canInhabit
        exact .inr resRight))

end

end CompilerTyp

namespace Trm

section

variable {serial}

/-- Semantic compatibility of term application (`Trm.isTyped.apply`)[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem isSemanticallyTypedApply {functionTerm : Trm serial} {argumentTerm callee result}
    (fnSound : functionTerm.isSemanticallyTyped callee) (callSound : callee.hasSemanticCallResult argumentTerm result) :
    isSemanticallyTyped (.apply functionTerm argumentTerm) result := by
  refine ⟨callSound.2.1, λ env step ctxHolds fuel budgetBounded => ?_⟩
  cases fuel with
  | zero =>
    simp only [Trm.evaluate]
  | succ rest =>
    have powSucc : 3 ^ (rest + 1) = 3 ^ rest * 3 := Nat.pow_succ 3 rest
    have subBudget : 3 ^ rest ≤ step := by omega
    have fnCtx : env.canInhabit callee.captured serial step := by
      simpa only [callSound.2.2.1] using ctxHolds
    have fnOutcome := fnSound.2 env step fnCtx rest subBudget
    simp only [Trm.evaluate]
    revert fnOutcome
    cases functionTerm.evaluate env rest with
    | outOfFuel => exact λ _ => trivial
    | yield fnOpt =>
      cases fnOpt with
      | none => exact id
      | some fnVal =>
        intro fnHolds
        simp only [Rec.Outcome.flatMap, Option.elim]
        have ctxAtFn := (env.canInhabitSiProp result.captured serial).closed ctxHolds
          (Nat.sub_le step (3 ^ rest))
        have argSafe := callSound.2.2.2 env (step - 3 ^ rest) ctxAtFn fnVal fnHolds
        have argBudget : 3 ^ rest ≤ step - 3 ^ rest := by omega
        have argOutcome := argSafe rest argBudget
        revert argOutcome
        cases argumentTerm.evaluate env rest with
        | outOfFuel => exact λ _ => trivial
        | yield argOpt =>
          cases argOpt with
          | none => exact id
          | some argVal =>
            intro callSafe
            dsimp only
            have callBudget : 3 ^ rest ≤ step - 3 ^ rest - 3 ^ rest := by omega
            have callOutcome := callSafe rest callBudget
            have stepEq : step - 3 ^ rest - 3 ^ rest - 3 ^ rest = step - 3 ^ (rest + 1) := by omega
            revert callOutcome
            cases fnVal.apply argVal rest with
            | outOfFuel => exact id
            | yield resOpt =>
              cases resOpt with
              | none => exact id
              | some _ =>
                rw [stepEq]
                exact id

/-- Semantic compatibility of step-eliminating `Trm.skip` (`Trm.isTyped.skip`)[^dot-iris].

[^dot-iris]: Corresponds to `sT_Skip` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem isSemanticallyTypedSkip {innerTerm : Trm serial} {innerTyp ctx}
    (innerSound : innerTerm.isSemanticallyTyped ⟨serial, .TLater innerTyp, ctx⟩) :
    isSemanticallyTyped (.skip innerTerm) ⟨serial, innerTyp, ctx⟩ := by
  refine ⟨rfl, λ env step ctxHolds fuel budgetBounded => ?_⟩
  cases fuel with
  | zero =>
    simp only [Trm.evaluate]
  | succ rest =>
    have powSucc : 3 ^ (rest + 1) = 3 ^ rest * 3 := Nat.pow_succ 3 rest
    have positiveRest : 1 ≤ 3 ^ rest := Nat.one_le_pow rest 3 (by decide)
    let shiftedStep := (step - 3 ^ (rest + 1)) + 1 + 3 ^ rest
    have shiftedBounded : shiftedStep ≤ step := by omega
    have ctxAtShifted := (env.canInhabitSiProp ctx serial).closed ctxHolds shiftedBounded
    have stepEq : shiftedStep - 3 ^ rest = (step - 3 ^ (rest + 1)) + 1 :=
      Nat.add_sub_cancel ((step - 3 ^ (rest + 1)) + 1) (3 ^ rest)
    have innerOutcome := innerSound.2 env shiftedStep ctxAtShifted rest
      (Nat.le_add_left (3 ^ rest) ((step - 3 ^ (rest + 1)) + 1))
    simp only [Trm.evaluate]
    revert innerOutcome
    cases innerTerm.evaluate env rest with
    | outOfFuel => exact id
    | yield resOpt =>
      cases resOpt with
      | none => exact id
      | some resVal =>
        intro laterHolds
        rw [stepEq] at laterHolds
        unfold ExeVal.canInhabit at laterHolds
        exact laterHolds (step - 3 ^ (rest + 1)) (Nat.lt_succ_self _)

/-- Semantic compatibility of term subsumption (`Trm.isTyped.subsumption`)[^dot-iris].

[^dot-iris]: Corresponds to `sT_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
private theorem isSemanticallyTypedSubsumption {term : Trm serial} {source target}
    (baseSound : term.isSemanticallyTyped source) (subSound : source.isSemanticSubtype target) :
    term.isSemanticallyTyped target := by
  refine ⟨subSound.1.symm.trans baseSound.1, λ env step ctxHolds => ?_⟩
  have baseCtx : env.canInhabit source.captured serial step := by
    simpa only [subSound.2.1] using ctxHolds
  have baseSafe := baseSound.2 env step baseCtx
  refine isSafeMonotone baseSafe (λ resVal subStep subStepStrict sourceHolds => ?_)
  have subCtx : env.canInhabit source.captured source.serial subStep := by
    have closedCtx : env.canInhabit source.captured serial subStep :=
      (env.canInhabitSiProp source.captured serial).closed baseCtx (Nat.le_of_lt subStepStrict)
    simpa only [baseSound.1] using closedCtx
  exact subSound.2.2 env subStep subCtx resVal sourceHolds

end

end Trm

mutual

/-- Proof of the fundamental subtyping conjecture: every declarative subtyping derivation holds
semantically[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
theorem CompilerTyp.fundamentalSubtypingHolds : CompilerTyp.fundamentalSubtyping
  | source, _, .reflexive => CompilerTyp.isSemanticSubtypeReflexive source
  | _, _, .transitive left right =>
    CompilerTyp.isSemanticSubtypeTransitive
      (CompilerTyp.fundamentalSubtypingHolds left) (CompilerTyp.fundamentalSubtypingHolds right)
  | _, _, .top =>
    ⟨rfl, rfl, λ _ _ _ _ _ => by
      unfold ExeVal.canInhabit
      trivial⟩
  | _, _, .bottom =>
    ⟨rfl, rfl, λ _ _ _ _ botHolds => by
      unfold ExeVal.canInhabit at botHolds
      exact False.elim botHolds⟩
  | _, _, .andLeft =>
    ⟨rfl, rfl, λ _ _ _ _ andHolds => by
      unfold ExeVal.canInhabit at andHolds
      exact andHolds.1⟩
  | _, _, .andRight =>
    ⟨rfl, rfl, λ _ _ _ _ andHolds => by
      unfold ExeVal.canInhabit at andHolds
      exact andHolds.2⟩
  | _, _, .andIntroduction left right =>
    CompilerTyp.isSemanticSubtypeAndIntroduction
      (CompilerTyp.fundamentalSubtypingHolds left) (CompilerTyp.fundamentalSubtypingHolds right)
  | _, _, .orLeft =>
    ⟨rfl, rfl, λ _ _ _ _ leftHolds => by
      unfold ExeVal.canInhabit
      exact .inl leftHolds⟩
  | _, _, .orRight =>
    ⟨rfl, rfl, λ _ _ _ _ rightHolds => by
      unfold ExeVal.canInhabit
      exact .inr rightHolds⟩
  | _, _, .orElimination left right =>
    CompilerTyp.isSemanticSubtypeOrElimination
      (CompilerTyp.fundamentalSubtypingHolds left) (CompilerTyp.fundamentalSubtypingHolds right)
  | _, _, .member lower upper =>
    CompilerTyp.isSemanticSubtypeMember
      (CompilerTyp.fundamentalSubtypingHolds lower) (CompilerTyp.fundamentalSubtypingHolds upper)
  | _, _, .tighten => CompilerTyp.isSemanticSubtypeTighten
  | _, _, .function domain codomain =>
    CompilerTyp.isSemanticSubtypeFunction
      (CompilerTyp.fundamentalSubtypingHolds domain) (CompilerTyp.fundamentalSubtypingHolds codomain)
  | _, _, .selectionLower pathTyped =>
    CompilerTyp.isSemanticSubtypeSelectionLower (Pure.pureFundamental pathTyped)
  | _, _, .selectionUpper pathTyped =>
    CompilerTyp.isSemanticSubtypeSelectionUpper (Pure.pureFundamental pathTyped)
  | _, _, .singleton checked =>
    CompilerTyp.isSemanticSubtypeSingleton ((Trm.termFundamental checked).2 _ rfl)
  | _, _, .selectionAlias memberTyped left right =>
    CompilerTyp.isSemanticSubtypeSelectionAlias
      ((Trm.termFundamental memberTyped).2 _ rfl) (Pure.pureFundamental left) (Pure.pureFundamental right)

/-- Mutual soundness step for declarative pure-path typing under `Pure.isDisjunctivelyTyped`. -/
private theorem Pure.pureFundamental {serial} {path : Pure serial} {typ}
    (derivation : path.isTyped typ) :
    path.isDisjunctivelyTyped typ :=
  match derivation with
  | .variable hasVariable => Pure.isDisjunctivelyTypedVariable hasVariable
  | .literal repr =>
    ⟨rfl, .inl ⟨rfl, λ env _ _ => ⟨⟨_, .lit repr, env⟩, rfl, by
      unfold ExeVal.canInhabit
      trivial⟩⟩⟩
  | .function => ⟨rfl, .inr ⟨_, _, _, rfl, .reflexive, CompilerTyp.isSemanticSubtypeReflexive _⟩⟩
  | .primitiveFunction sound => ⟨rfl, .inl (Pure.primitiveFunctionSoundness sound)⟩
  | .onlyTypeDefinition => Pure.isDisjunctivelyTypedOnlyTypeDefinition
  | .singleton checked => Pure.isDisjunctivelyTypedSingleton ((Trm.termFundamental checked).2 _ rfl)
  | .subsumption base subtype =>
    Pure.isDisjunctivelyTypedSubsumption
      (Pure.pureFundamental base) subtype (CompilerTyp.fundamentalSubtypingHolds subtype)

/-- Mutual soundness step for declarative call-site typing `CompilerTyp.hasCallResult`. -/
private theorem CompilerTyp.callFundamental {serial} {callee : CompilerTyp} {argument : Trm serial} {result}
    (derivation : callee.hasCallResult argument result) :
    callee.hasSemanticCallResult argument result :=
  match derivation with
  | .pure typed instantiates =>
    CompilerTyp.hasSemanticCallResultPure ((Trm.termFundamental typed).2 _ rfl) instantiates
  | .avoid argTyped domain widened fresh =>
    CompilerTyp.hasSemanticCallResultAvoid
      (Trm.termFundamental argTyped).1
      (CompilerTyp.fundamentalSubtypingHolds domain)
      (CompilerTyp.fundamentalSubtypingHolds widened)
      fresh
  | .subsumption subtype call =>
    CompilerTyp.hasSemanticCallResultSubsumption
      (CompilerTyp.fundamentalSubtypingHolds subtype) (CompilerTyp.callFundamental call)
  | .and left right =>
    CompilerTyp.hasSemanticCallResultAnd (CompilerTyp.callFundamental left) (CompilerTyp.callFundamental right)
  | .or left right =>
    CompilerTyp.hasSemanticCallResultOr (CompilerTyp.callFundamental left) (CompilerTyp.callFundamental right)

/-- Mutual soundness step for declarative term typing `Trm.isTyped`, pairing operational safety with pure-term
inversion. -/
private theorem Trm.termFundamental {serial} {term : Trm serial} {typ}
    (derivation : term.isTyped typ) :
    term.isSemanticallyTyped typ ∧
      ∀ candidate : Pure serial,
        term = .pure candidate → candidate.isSemanticallyTyped typ :=
  match derivation with
  | .pure pathTyped check =>
    let pathPure := Pure.resolveDisjunctive (Pure.pureFundamental pathTyped)
      (λ isFunction => (Trm.termFundamental (check isFunction)).1)
    ⟨Pure.isSemanticallyTypedToTerm pathPure, λ _ termEq => by cases termEq; exact pathPure⟩
  | .apply fnTyped call =>
    ⟨Trm.isSemanticallyTypedApply (Trm.termFundamental fnTyped).1 (CompilerTyp.callFundamental call),
      λ _ termEq => nomatch termEq⟩
  | .skip termTyped =>
    ⟨Trm.isSemanticallyTypedSkip (Trm.termFundamental termTyped).1, λ _ termEq => nomatch termEq⟩
  | .subsumption base subtype =>
    let baseResult := Trm.termFundamental base
    let subtypeResult := CompilerTyp.fundamentalSubtypingHolds subtype
    ⟨Trm.isSemanticallyTypedSubsumption baseResult.1 subtypeResult,
      λ candidate termEq => Pure.isSemanticallyTypedSubsumption (baseResult.2 candidate termEq) subtypeResult⟩

end

namespace Trm

/-- Proof of the fundamental typing conjecture: every declaratively well-typed term is semantically
well-typed[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_typed` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
theorem fundamentalSoundnessHolds : Trm.fundamentalSoundness :=
  λ derivation => (Trm.termFundamental derivation).1

/-- Proof of end-to-end type soundness: no closed well-typed term ever evaluates to `.yield none`[^dot-iris].

[^dot-iris]: Corresponds to `type_soundness` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
theorem typeSoundnessHolds : Trm.typeSoundness := by
  intro term typ termTyped fuel stuckEq
  have safeAtBudget := (Trm.fundamentalSoundnessHolds termTyped).2 .empty (3 ^ fuel) trivial fuel (Nat.le_refl _)
  rw [stuckEq] at safeAtBudget
  exact safeAtBudget

/-- Proof of strengthened value soundness: every value produced by a closed well-typed term satisfies its semantic
type at all step indices[^dot-iris].

[^dot-iris]: Value-level strengthening of `type_soundness` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/fundamental.v`). -/
theorem valueSoundnessHolds : Trm.valueSoundness := by
  intro term typ val termTyped fuel evalEq step
  have safeAtShifted := (Trm.fundamentalSoundnessHolds termTyped).2 .empty (step + 3 ^ fuel) trivial fuel
    (Nat.le_add_left (3 ^ fuel) step)
  rw [evalEq] at safeAtShifted
  simpa only [Nat.add_sub_cancel] using safeAtShifted

end Trm

end Lp2lc.Active.SysDDiamond
