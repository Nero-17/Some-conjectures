import DivisorTable

namespace FujiiPaper.PrimeBits
open Lean Elab Term

private def signedLiteral (c : Int) : TermElabM (TSyntax `term) := do
  let n := Syntax.mkNumLit (toString c.natAbs)
  if c < 0 then `((-$n : ℤ)) else `(($n : ℤ))

/-- Build balanced segment proofs. Evaluation supplies candidate numerals;
the leaves check both the sieve equality and the count equality in the kernel. -/
private partial def verifySegment (s w : Nat) (a : Int) :
    TermElabM (Int × Nat × TSyntax `term) := do
  let sn := Syntax.mkNumLit (toString s)
  let wn := Syntax.mkNumLit (toString w)
  let an ← signedLiteral a
  if w ≤ 1024 then
    let bits := sieveWord countDivisors (s+1) w
    let (b,z) := blockState bits s a w
    let word := Syntax.mkNumLit (toString bits)
    let bn ← signedLiteral b
    let zn := Syntax.mkNumLit (toString z)
    let proof ← `(@segment_of_count_word $sn $wn $word $an $bn $zn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    return (b,z,proof)
  else
    let l := w/2
    let (b,u,left) ← verifySegment s l a
    let (c,z,right) ← verifySegment (s+l) (w-l) b
    let proof ← `(@Segment.join $sn $(Syntax.mkNumLit (toString l))
      $(Syntax.mkNumLit (toString (w-l))) $an $(← signedLiteral b) $(← signedLiteral c)
      $(Syntax.mkNumLit (toString u)) $(Syntax.mkNumLit (toString z)) $left $right)
    return (c,u+z,proof)

/-- Verify a segment whose starting lead is minus the supplied nonnegative integer. -/
elab "count_segment% " s:num w:num magnitude:num : term => do
  let (_,_,proof) ← verifySegment s.getNat w.getNat (-(magnitude.getNat : Int))
  elabTerm proof none

end FujiiPaper.PrimeBits
