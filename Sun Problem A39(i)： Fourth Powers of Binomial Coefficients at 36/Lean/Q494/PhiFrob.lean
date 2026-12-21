import Q494.PhiLocalUnits

noncomputable section
namespace Q494.PhiEisenstein

variable {R : Type*} [CommRing R]

private def dilation (p : ℕ) : ℤ →+ ℤ where
  toFun n := (p : ℤ) * n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private theorem dilation_order (p : ℕ) (hp : 0 < p) (m n : ℤ) :
    dilation p m ≤ dilation p n ↔ m ≤ n :=
  mul_le_mul_iff_right₀ (show (0 : ℤ) < p by exact_mod_cast hp)

private theorem dilation_inj (p : ℕ) (hp : 0 < p) : Function.Injective (dilation p) :=
  fun _ _ h => le_antisymm ((dilation_order p hp _ _).mp h.le)
    ((dilation_order p hp _ _).mp h.ge)

private def dilateOrder (p : ℕ) (hp : 0 < p) : ℤ ↪o ℤ :=
  ⟨⟨dilation p, dilation_inj p hp⟩, dilation_order p hp _ _⟩

def laurentExpand (p : ℕ) (hp : 0 < p) : LaurentSeries R →+* LaurentSeries R :=
  HahnSeries.embDomainRingHom (dilation p) (dilation_inj p hp) (dilation_order p hp)

theorem expand_coeff_mul (p : ℕ) (hp : 0 < p) (s : LaurentSeries R) (n : ℤ) :
    (laurentExpand p hp s).coeff (p * n) = s.coeff n :=
  HahnSeries.embDomain_coeff (f := dilateOrder p hp) (x := s) (a := n)

theorem expand_coeff_zero (p : ℕ) (hp : 0 < p) (s : LaurentSeries R) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : (laurentExpand p hp s).coeff n = 0 := by
  apply HahnSeries.embDomain_notin_range (f := dilateOrder p hp) (x := s)
  rintro ⟨m, hm⟩
  exact hn ⟨m, hm.symm⟩

theorem expand_single (p : ℕ) (hp : 0 < p) (n : ℤ) (a : R) :
    laurentExpand p hp (HahnSeries.single n a) = HahnSeries.single (p * n) a :=
  HahnSeries.embDomain_single (f := dilateOrder p hp) (g := n) (r := a)

theorem expand_powerSeries (p : ℕ) (hp : 0 < p) (f : PowerSeries R) :
    laurentExpand p hp (f : LaurentSeries R) =
      (PowerSeries.expand p hp.ne' f : LaurentSeries R) := by
  ext n
  by_cases hd : (p : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hsign : (p : ℤ) * m < 0 ↔ m < 0 := by
      have hpos : (0 : ℤ) < p := by exact_mod_cast hp
      constructor
      · intro hn
        exact lt_of_not_ge (fun hm => hn.not_ge (mul_nonneg hpos.le hm))
      · exact mul_neg_of_pos_of_neg hpos
    rw [expand_coeff_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    simp only [hsign,
      Int.natAbs_mul, Int.natAbs_natCast, PowerSeries.coeff_expand_mul]
  · rw [expand_coeff_zero p hp _ hd, PowerSeries.coeff_coe]
    split
    · rfl
    · rename_i hnonneg
      symm
      apply PowerSeries.coeff_expand_of_not_dvd
      intro hdiv
      apply hd
      have hcast : (p : ℤ) ∣ (n.natAbs : ℤ) := by exact_mod_cast hdiv
      rwa [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hnonneg)] at hcast

theorem expand_substitution (p : ℕ) (hp : 0 < p) (f : PowerSeries R) :
    laurentExpand p hp (f : LaurentSeries R) =
      ((PowerSeries.subst ((PowerSeries.X : PowerSeries R) ^ p) f : PowerSeries R) :
        LaurentSeries R) := by
  rw [expand_powerSeries, PowerSeries.expand_apply]

variable {p : ℕ} [Fact p.Prime]

theorem prime_expand_pow (f : PowerSeries (ZMod p)) :
    PowerSeries.expand p (Fact.out : p.Prime).ne_zero f = f^p := by
  have hf : frobenius (ZMod p) p = RingHom.id _ := by
    apply RingHom.ext
    intro a
    exact ZMod.pow_card a
  have he := MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero
    (f := (f : MvPowerSeries Unit (ZMod p)))
  rw [hf, MvPowerSeries.map_id] at he
  exact he

theorem prime_laurent_expand_pow (s : LaurentSeries (ZMod p)) :
    laurentExpand p (Fact.out : p.Prime).pos s = s^p := by
  have hpow (n : ℤ) (f : PowerSeries (ZMod p)) :
      laurentExpand p (Fact.out : p.Prime).pos
          (HahnSeries.single n 1 * (f : LaurentSeries (ZMod p))) =
        (HahnSeries.single n 1 * (f : LaurentSeries (ZMod p)))^p := by
    rw [map_mul, expand_single, expand_powerSeries, prime_expand_pow, mul_pow,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul, PowerSeries.coe_pow]
  have he := hpow s.order s.powerSeriesPart
  rwa [LaurentSeries.single_order_mul_powerSeriesPart] at he

theorem reduce_expand (s : LaurentSeries (ZMod (p^2))) :
    laurentReduction p (laurentExpand p (Fact.out : p.Prime).pos s) =
      laurentExpand p (Fact.out : p.Prime).pos (laurentReduction p s) := by
  ext n
  change reduceCoeff p ((laurentExpand p (Fact.out : p.Prime).pos s).coeff n) = _
  by_cases hd : (p : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [expand_coeff_mul, expand_coeff_mul]
    rfl
  · rw [expand_coeff_zero _ _ _ hd, expand_coeff_zero _ _ _ hd, map_zero]

set_option synthInstance.maxHeartbeats 150000 in
theorem frobenius_congruence (s : LaurentSeries (ZMod (p^2))) :
    (p : LaurentSeries (ZMod (p^2))) ∣ laurentExpand p (Fact.out : p.Prime).pos s - s^p := by
  apply laurent_reduce_dvd
  rw [map_sub, reduce_expand, prime_laurent_expand_pow, map_pow, sub_self]

end Q494.PhiEisenstein
