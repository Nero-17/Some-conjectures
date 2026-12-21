import PrimeBits
import CountWindow

namespace FujiiPaper.PrimeBits

/-- A segment records the outgoing lead and total positive deficit for indices
start+1 through start+width, given the stated incoming lead. -/
def Segment (start width : ℕ) (incoming outgoing : ℤ) (loss : ℕ) : Prop :=
  modFourLead start = incoming →
    modFourLead (start+width) = outgoing ∧
      (∑ j ∈ Finset.range width, countDeficit (start+1+j)) = loss

theorem Segment.join {start w v : ℕ} {a b c : ℤ} {u z : ℕ}
    (left : Segment start w a b u) (right : Segment (start+w) v b c z) :
    Segment start (w+v) a c (u+z) := by
  intro h
  obtain ⟨hl,hu⟩ := left h
  obtain ⟨hr,hz⟩ := right hl
  refine ⟨by simpa [Nat.add_assoc] using hr, ?_⟩
  rw [Finset.sum_range_add,hu]
  simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using congrArg (u+·) hz

private def stepLead (n : ℕ) (marked : Bool) (c : ℤ) :=
  if marked then c else if n%4 = 1 then c+1 else if n%4 = 3 then c-1 else c

private theorem stepLead_eq {n : ℕ} (marked : Bool) (hp : (n+1).Prime ↔ marked = false) :
    stepLead (n+1) marked (modFourLead n) = modFourLead (n+1) := by
  have h1 (m : ℕ) : modFourCount m (n+1) = modFourCount m n +
      if (n+1).Prime ∧ (n+1)%4=m then 1 else 0 := by simp [modFourCount,Nat.count_succ]
  cases marked <;> simp_all [stepLead,modFourLead,h1] <;> split_ifs <;> simp_all <;> omega

/-- Evaluate a verified block using its composite flags. -/
def blockState (word start : ℕ) (incoming : ℤ) : ℕ → ℤ × ℕ
  | 0 => (incoming,0)
  | j+1 =>
    let (c,total) := blockState word start incoming j
    let next := stepLead (start+1+j) (word.testBit j) c
    (next,total+(1+next).toNat)

theorem segment_of_word {start width word : ℕ} {incoming outgoing : ℤ} {loss : ℕ}
    (hw : ∀ j < width, (start+1+j).Prime ↔ word.testBit j = false)
    (he : blockState word start incoming width = (outgoing,loss)) :
    Segment start width incoming outgoing loss := by
  intro hin
  have eqv (j : ℕ) (hj : j ≤ width) : blockState word start incoming j =
      (modFourLead (start+j), ∑ i ∈ Finset.range j, countDeficit (start+1+i)) := by
    induction j with
    | zero => simp [blockState,hin]
    | succ j ih =>
      rw [blockState,ih (by omega),Finset.sum_range_succ]
      have same : start+1+j = (start+j)+1 := by omega
      have hh := hw j (by omega)
      rw [same] at hh ⊢
      dsimp only
      rw [stepLead_eq _ hh]
      rfl
  rw [eqv width le_rfl] at he
  exact Prod.mk.inj he

theorem segment_of_sieve {start width bound : ℕ} {incoming outgoing : ℤ} {loss : ℕ}
    (hstart : 0 < start) (hbound : start+width < (bound+1)^2)
    (h : blockState (sieveWord (smallPrimeDivisors bound) (start+1) width) start incoming width =
      (outgoing,loss)) : Segment start width incoming outgoing loss := by
  exact segment_of_word (fun j hj => prime_iff_block_bit hj (by omega) (by omega)) h

/-- Check the sieve word once and use its literal value for every bit lookup. -/
theorem segment_of_literal {start width bound word : ℕ} {incoming outgoing : ℤ} {loss : ℕ}
    (hstart : 0 < start) (hbound : start+width < (bound+1)^2)
    (hw : sieveWord (smallPrimeDivisors bound) (start+1) width = word)
    (hs : blockState word start incoming width = (outgoing,loss)) :
    Segment start width incoming outgoing loss :=
  segment_of_sieve hstart hbound (hw.symm ▸ hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem first_exception_segment : Segment 26832 94 (-1) 0 64 := by
  exact segment_of_sieve (bound := 164) (by decide) (by decide) (by decide +kernel)

/-- Supply a candidate word during elaboration. The equality premise of
`segment_of_literal` independently checks the numeral in the kernel. -/
elab "sieve_word% " start:num width:num bound:num : term =>
  return Lean.mkNatLit (sieveWord (smallPrimeDivisors bound.getNat) (start.getNat+1) width.getNat)

end FujiiPaper.PrimeBits
