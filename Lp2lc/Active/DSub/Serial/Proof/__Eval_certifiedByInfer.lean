import «Lp2lc».Active.DSub.Serial.__Eval_certifiedByInfer

namespace Lp2lc.Active.DSub.AST.CertifiedByInfer

/-- A successful certificate retains the closure supplied by evaluation. -/
theorem certifyValue : Conjecture.certifyValue := by
  intro value expected fuel result h
  simp only [certify] at h
  repeat split at h
  all_goals cases h
  rfl

end Lp2lc.Active.DSub.AST.CertifiedByInfer
