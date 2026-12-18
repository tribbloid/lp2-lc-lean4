import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond

def bFalse := "false"

def bTrue := "true"

def vFalse : Val := .lit bFalse

def vTrue : Val := .lit bTrue

namespace Val

def idFn : Val :=
  .fn .TLit (.mk (λ _ => .TLit)) (.mk (λ x => .pure (.ref x .same)))

end Val

end Tests.SysDDiamond.Sanity
