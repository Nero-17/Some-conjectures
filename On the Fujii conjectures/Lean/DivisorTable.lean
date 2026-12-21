import CountBlocks

namespace FujiiPaper.PrimeBits

private def primeRange (s w : ℕ) :=
  ((List.range w).map (s+·)).filter (fun n => decide n.Prime)

private theorem primeRange_join (s w v : ℕ) {l r : List ℕ}
    (hl : primeRange s w = l) (hr : primeRange (s+w) v = r) :
    primeRange s (w+v) = l ++ r := by
  rw [← hl,← hr]
  simp [primeRange,List.range_add,List.map_append,List.filter_append,
    List.map_map,Function.comp_def,Nat.add_assoc]

local elab "prime_list% " s:num w:num : term =>
  return Lean.toExpr (primeRange s.getNat w.getNat)

open Lean Elab Term in
private partial def tableProof (s w : Nat) : TermElabM (TSyntax `term) := do
  let a := Syntax.mkNumLit (toString s)
  let n := Syntax.mkNumLit (toString w)
  if w ≤ 32 then
    `(show primeRange $a $n = prime_list% $a $n from by decide +kernel)
  else
    let m := w/2
    let l := Syntax.mkNumLit (toString m)
    let r := Syntax.mkNumLit (toString (w-m))
    let lp ← tableProof s m
    let rp ← tableProof (s+m) (w-m)
    `(primeRange_join $a $l $r (l := prime_list% $a $l)
      (r := prime_list% $(Syntax.mkNumLit (toString (s+m))) $r) $lp $rp)

open Lean Elab Term in
local elab "table_proof% " s:num w:num : term => do
  elabTerm (← tableProof s.getNat w.getNat) none

/-- A literal table of the potential prime divisors up to sqrt(3,000,000). -/
def countDivisors : List ℕ := prime_list% 0 1733

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem countDivisors_eq : smallPrimeDivisors 1732 = countDivisors := by
  have h : primeRange 0 1733 = countDivisors := table_proof% 0 1733
  simpa [primeRange,smallPrimeDivisors] using h

theorem segment_of_count_word {s w word : ℕ} {a b : ℤ} {z : ℕ}
    (lo : 0 < s) (hi : s+w < 1733^2)
    (bits : sieveWord countDivisors (s+1) w = word) (state : blockState word s a w = (b,z)) :
    Segment s w a b z :=
  segment_of_literal (bound := 1732) lo hi (countDivisors_eq.symm ▸ bits) state

end FujiiPaper.PrimeBits
