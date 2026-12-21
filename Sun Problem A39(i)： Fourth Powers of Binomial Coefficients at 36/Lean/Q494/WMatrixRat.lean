import Q494.PJetRec
import Q494.WMatrixRed

namespace Q494

def wmRat (p : ℕ) (x : ℚ) (y : ZMod (p^2)) : Prop :=
  ∃ (d : ℕ) (a : ℤ), IsUnit (d : ZMod (p^2)) ∧ (d : ℚ) * x = a ∧ (d : ZMod (p^2)) * y = a

theorem wmRat_int (p : ℕ) (n : ℤ) : wmRat p n n :=
  ⟨1, n, by simp, by simp, by simp⟩

theorem wmRat_nat (p n : ℕ) : wmRat p n n := by
  simpa using wmRat_int p (n : ℤ)

namespace wmRat
variable {p : ℕ} {x w : ℚ} {y z : ZMod (p^2)}

theorem zero (h : wmRat p 0 y) : y = 0 := by
  obtain ⟨d,a,u,hx,hy⟩ := h
  have ha : a = 0 := by simpa using hx.symm
  apply u.mul_right_inj.mp
  simpa [ha] using hy

theorem add (h : wmRat p x y) (k : wmRat p w z) : wmRat p (x + w) (y + z) := by
  obtain ⟨d,a,u,hx,hy⟩ := h
  obtain ⟨e,b,v,hw,hz⟩ := k
  refine ⟨d*e, a*e + b*d, by rw [Nat.cast_mul]; exact u.mul v, ?_, ?_⟩
  · push_cast
    rw [← hx, ← hw]
    ring
  · push_cast
    rw [← hy, ← hz]
    ring

theorem sub (h : wmRat p x y) (k : wmRat p w z) : wmRat p (x - w) (y - z) := by
  obtain ⟨d,a,u,hx,hy⟩ := h
  obtain ⟨e,b,v,hw,hz⟩ := k
  refine ⟨d*e, a*e - b*d, by rw [Nat.cast_mul]; exact u.mul v, ?_, ?_⟩
  · push_cast
    rw [← hx, ← hw]
    ring
  · push_cast
    rw [← hy, ← hz]
    ring

theorem mul (h : wmRat p x y) (k : wmRat p w z) : wmRat p (x * w) (y * z) := by
  obtain ⟨d,a,u,hx,hy⟩ := h
  obtain ⟨e,b,v,hw,hz⟩ := k
  refine ⟨d*e, a*b, by rw [Nat.cast_mul]; exact u.mul v, ?_, ?_⟩
  · push_cast
    rw [← hx, ← hw]
    ring
  · push_cast
    rw [← hy, ← hz]
    ring

theorem unique (h : wmRat p x y) (k : wmRat p x z) : y = z := by
  apply sub_eq_zero.mp
  exact zero (by simpa only [sub_self] using h.sub k)

theorem pow (h : wmRat p x y) (n : ℕ) : wmRat p (x^n) (y^n) := by
  induction n with
  | zero => simpa using wmRat_nat p 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {f : ℕ → ℚ} {g : ℕ → ZMod (p^2)} (n : ℕ)
    (h : ∀ j < n, wmRat p (f j) (g j)) :
    wmRat p (∑ j ∈ Finset.range n, f j) (∑ j ∈ Finset.range n, g j) := by
  induction n with
  | zero => simpa using wmRat_nat p 0
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

end wmRat

theorem wm_harmonic_cast {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    wmRat p (harmonic n) (harmonicCoeff (p^2) n) := by
  unfold harmonic harmonicCoeff
  apply wmRat.sum
  intro j hj
  have hp : p.Prime := Fact.out
  have hc : (j+1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by omega : 0 < j+1) h
      omega)).symm
  have hu : IsUnit ((j+1 : ℕ) : ZMod (p^2)) :=
    (ZMod.unitOfCoprime _ (hc.pow_right 2)).isUnit
  refine ⟨j+1, 1, hu, ?_, ?_⟩
  · have hpos : (j : ℚ)+1 ≠ 0 := by positivity
    simp [hpos]
  · simpa using ZMod.mul_inv_of_unit _ hu

theorem wm_log_cast {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    wmRat p (franelG n) (logCoeff (p^2) n) := by
  unfold franelG logCoeff
  refine wmRat.mul (by simpa using wmRat_nat p 4) ?_
  apply wmRat.sum
  intro j _
  exact ((wmRat_nat p (n.choose j)).pow 4).mul
    ((wm_harmonic_cast hn).sub (wm_harmonic_cast (by omega)))

end Q494
