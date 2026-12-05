import «Lp2lc».Active.DSub.Serial.Infer

namespace Lp2lc.Active.DSub.AST

open Lp2lc.Active.Util

namespace CertifiedByInfer

/-- A returned value whose independently inferred type passes the existing subtype check. -/
abbrev CertifiedVal (typ : CompilerTyp) :=
  {value : ExeVal // (value.value.asTrm.infer value.captured).isDecidable
    (λ actual => ∃ fuel, actual.subtype typ .empty fuel = .yield true)}

/-- Certified evaluation preserves runtime corruption and may exhaust its fuel. -/
abbrev Result (typ : CompilerTyp) := Rec (Return (CertifiedVal typ))

end CertifiedByInfer

/-- Evaluate an independently inferred term and certify its returned value at the inferred type. -/
def eval_certified {n} (self : Trm n) (bindings : ExeBindings := .empty)
    {inferFuel : Nat} {typ : CompilerTyp}
    (hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ :=
  sorry

end Lp2lc.Active.DSub.AST
