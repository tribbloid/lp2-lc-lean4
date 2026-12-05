/-
(x ≤ y) ⇒
  (Antitone) F(x) ≥ F(y), G0(_, x) ≥ G0(_, y)
  (Monotone) G0(x, _) ≤ G0(y, _)
  (function ordering) A(x) ≥ B(y) ⇒ A ≥ B
  (equality) FG(t) = F(G(t)),  G(t) = G0(t, x ⇒ F(x)), H(t) = G0(t, x ⇒ FG(x))

question: H(⊤) ≤ G(H(⊤)) ?

(the classic solver only converges)

-/
