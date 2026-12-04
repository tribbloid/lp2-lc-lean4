
/-
function ordering:
- x <= y, F(x) >= G(y) => F >= G

Antitone:
- F(x)
- G0(_, y)

Monotone:
- G0(x, _)

Equality:
- x <= t => G(t) = G0(t, x => F(x))
- FG(t) = F(G(t))
- H(t) = G0(t, x => FG(x))
-/
