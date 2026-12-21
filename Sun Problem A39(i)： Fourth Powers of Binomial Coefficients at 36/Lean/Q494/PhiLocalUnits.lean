import Q494.PhiLaurent

noncomputable section
namespace Q494.PhiEisenstein

variable {p : ℕ} [Fact p.Prime]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

local instance (priority := high) seriesMonoid (n : ℕ) :
    CommMonoid (LaurentSeries (ZMod n)) :=
  (inferInstance : CommRing (LaurentSeries (ZMod n))).toCommMonoid

theorem laurent_reduce_surjective : Function.Surjective (laurentReduction p) := by
  let lift : ZeroHom (ZMod p) (ZMod (p^2)) := ⟨fun a => a.val, by simp⟩
  intro s
  refine ⟨s.map lift, ?_⟩
  ext i
  change reduceCoeff p ((s.coeff i).val : ZMod (p^2)) = s.coeff i
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem laurent_reduce_dvd {s : LaurentSeries (ZMod (p^2))}
    (hs : laurentReduction p s = 0) : (p : LaurentSeries (ZMod (p^2))) ∣ s := by
  let div : ZeroHom (ZMod (p^2)) (ZMod (p^2)) := ⟨fun a => (a.val / p : ℕ), by simp⟩
  refine ⟨s.map div, ?_⟩
  ext i
  have hi := congrArg (fun t : LaurentSeries (ZMod p) => t.coeff i) hs
  change reduceCoeff p (s.coeff i) = 0 at hi
  rw [← ZMod.natCast_zmod_val (s.coeff i), map_natCast, ZMod.natCast_eq_zero_iff] at hi
  rw [← HahnSeries.single_zero_natCast, HahnSeries.coeff_single_zero_mul]
  change s.coeff i = (p : ZMod (p^2)) * (((s.coeff i).val / p : ℕ) : ZMod (p^2))
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hi, ZMod.natCast_zmod_val]

theorem laurent_isUnit_of_reduction {s : LaurentSeries (ZMod (p^2))}
    (hs : laurentReduction p s ≠ 0) : IsUnit s := by
  obtain ⟨t, ht⟩ := laurent_reduce_surjective (laurentReduction p s)⁻¹
  have hz : laurentReduction p (1 - s * t) = 0 := by
    rw [map_sub, map_one, map_mul, ht, mul_inv_cancel₀ hs, sub_self]
  have hp : (p : LaurentSeries (ZMod (p^2)))^2 = 0 := by
    rw [← Nat.cast_pow, ← HahnSeries.single_zero_natCast, ZMod.natCast_self]
    simp
  have hn : IsNilpotent (1 - s*t) := ⟨2, Newton.multiple_sq hp (laurent_reduce_dvd hz)⟩
  apply isUnit_of_mul_isUnit_left (y := t)
  simpa only [sub_sub_cancel] using hn.isUnit_one_sub

theorem diagonal_unit_to_laurent {A : Type*} [CommRing A]
    (d : A →+* ZMod (p^2)) (G : A →+* LaurentSeries (ZMod (p^2)))
    (hinj : Function.Injective G) {a : A} (ha : IsUnit (d a)) : IsUnit (G a) := by
  apply laurent_isUnit_of_reduction
  intro hz
  have hp : (p : LaurentSeries (ZMod (p^2)))^2 = 0 := by
    rw [← Nat.cast_pow, ← HahnSeries.single_zero_natCast, ZMod.natCast_self]
    simp
  obtain ⟨t, ht⟩ := laurent_reduce_dvd hz
  have he : (p : A) * a = 0 := by
    apply hinj
    rw [map_mul, map_natCast, ht, ← mul_assoc, ← pow_two, hp, zero_mul, map_zero]
  have hd := congrArg d he
  rw [map_mul, map_natCast, map_zero] at hd
  have hzero : (p : ZMod (p^2)) = 0 := by
    obtain ⟨v, hv⟩ := ha.exists_right_inv
    calc
      (p : ZMod (p^2)) = p * (d a * v) := by rw [hv, mul_one]
      _ = 0 := by rw [← mul_assoc, hd, zero_mul]
  have hl : p < p^2 := by
    have hg := (Fact.out : p.Prime).one_lt
    rw [pow_two]
    nlinarith
  exact Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos hl
    ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

end Q494.PhiEisenstein
