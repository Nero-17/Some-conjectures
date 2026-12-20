import Q494.T1CMReduction

namespace Q494.Modular
noncomputable section

private theorem integralSixPow (n : ℕ) : IsIntegral ℤ ((6 : ℂ) ^ n) := by
  apply IsIntegral.pow
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 6))

def cmIntegralSix : Subring ℂ where
  carrier := {z | ∃ n : ℕ, IsIntegral ℤ (z * 6 ^ n)}
  zero_mem' := ⟨0, by simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))⟩
  one_mem' := ⟨0, by simpa using integralSixPow 0⟩
  neg_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n, by rw [neg_mul]; exact hn.neg⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, show (x+y)*(6^n*6^m) = x*6^n*6^m + y*6^m*6^n by ring]
    exact (hn.mul (integralSixPow m)).add (hm.mul (integralSixPow n))
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact hn.mul hm

theorem cmIntegralSix_mem {z : ℂ} (hz : IsIntegral ℤ z) : z ∈ cmIntegralSix :=
  ⟨0, by simpa using hz⟩

theorem cmSixRing_le_integral : cmSixRing ≤ cmIntegralSix := by
  apply Subring.closure_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply cmIntegralSix_mem
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [cmRadical_sq]
    simpa using (show IsIntegral ℤ (algebraMap ℤ ℂ (-30)) from isIntegral_algebraMap)
  · refine ⟨1, ?_⟩
    norm_num
    simpa using integralSixPow 0

private theorem cmPrimeNonunit (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    ¬ IsUnit (p : cmIntegralSix) := by
  intro hu
  obtain ⟨x,hx⟩ := hu.exists_right_inv
  have he : (p : ℂ) * x.val = 1 := by
    simpa using congrArg (fun a : cmIntegralSix => a.val) hx
  obtain ⟨n,hn⟩ := x.property
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let f : ℚ →ₐ[ℤ] ℂ :=
    { toRingHom := algebraMap ℚ ℂ
      commutes' := by intro a; simp }
  have hq : IsIntegral ℤ ((6 : ℚ)^n / p) := by
    apply (isIntegral_algHom_iff f f.injective).mp
    have hval : f ((6 : ℚ)^n / p) = x.val * 6 ^ n := by
      rw [map_div₀, map_pow, map_natCast]
      norm_num
      apply (div_eq_iff hp0).mpr
      linear_combination -(6 : ℂ)^n * he
    rw [hval]
    exact hn
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hd : (p : ℤ) ∣ (6 : ℤ)^n := by
    refine ⟨a, ?_⟩
    have ha' := (eq_div_iff (show (p : ℚ) ≠ 0 by positivity)).mp ha
    rw [mul_comm] at ha'
    change (p : ℚ) * (a : ℚ) = (6 : ℚ)^n at ha'
    exact_mod_cast ha'.symm
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 6) (hprime.dvd_of_dvd_pow hd)
  omega

theorem cmCyclotomicReduction (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p), Nonempty (cmIntegralSix →+* K) := by
  have hproper : Ideal.span ({(p : cmIntegralSix)} : Set cmIntegralSix) ≠ ⊤ := by
    exact fun h => cmPrimeNonunit p hp (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (cmIntegralSix ⧸ M) := Ideal.Quotient.field M
  have hz : (p : cmIntegralSix ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hc : CharP (cmIntegralSix ⧸ M) p :=
    (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz) ▸ inferInstance
  exact ⟨cmIntegralSix ⧸ M, inferInstance, hc, ⟨Ideal.Quotient.mk M⟩⟩

end
end Q494.Modular

