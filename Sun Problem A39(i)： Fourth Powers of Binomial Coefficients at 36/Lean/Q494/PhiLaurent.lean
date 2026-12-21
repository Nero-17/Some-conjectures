import Q494.PhiLift

noncomputable section
namespace Q494.PhiEisenstein

variable {p : ℕ} [Fact p.Prime]

def laurentReduction (p : ℕ) :
    LaurentSeries (ZMod (p^2)) →+* LaurentSeries (ZMod p) where
  toFun s := s.map (reduceCoeff p)
  map_one' := by
    exact HahnSeries.map_one (reduceCoeff p).toMonoidWithZeroHom
  map_zero' := by
    ext i
    simp
  map_add' s t := by
    ext i
    simp
  map_mul' s t := by
    exact HahnSeries.map_mul (reduceCoeff p).toNonUnitalRingHom

theorem reduce_annihilator (a : ZMod (p^2)) (ha : (p : ZMod (p^2)) * a = 0) :
    reduceCoeff p a = 0 := by
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at ha
  have hd : p * p ∣ p * a.val := dvd_trans (dvd_of_eq (pow_two p).symm) ha
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos hd

theorem laurent_annihilator (s : LaurentSeries (ZMod (p^2)))
    (hs : (p : LaurentSeries (ZMod (p^2))) * s = 0) : laurentReduction p s = 0 := by
  ext i
  change reduceCoeff p (s.coeff i) = 0
  apply reduce_annihilator
  rw [← nsmul_eq_mul] at hs
  have hi := congrArg (fun t : LaurentSeries (ZMod (p^2)) => t.coeff i) hs
  change (p • s).coeff i = 0 at hi
  rw [HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul] at hi
  exact hi

theorem algebraic_power_relation {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]
    {s : L} (ha : IsAlgebraic k s) : ∃ n : ℕ, 1 < n ∧ s^n = s := by
  let E := IntermediateField.adjoin k ({s} : Set L)
  letI : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  letI : Finite E := Module.finite_of_finite k
  letI : Fintype E := Fintype.ofFinite E
  let u : E := ⟨s, IntermediateField.mem_adjoin_simple_self _ _⟩
  refine ⟨Fintype.card E, Fintype.one_lt_card, ?_⟩
  have he := congrArg (fun a : E => (a : L)) (FiniteField.pow_card u)
  change ((u ^ Fintype.card E : E) : L) = (u : L) at he
  rw [IntermediateField.coe_pow] at he
  exact he

theorem negative_order_no_relation {k : Type*} [Field k] {s : HahnSeries ℤ k}
    (hs : s.coeff (-1) ≠ 0) {n : ℕ} (hn : 1 < n) (he : s^n = s) : False := by
  have hneg : s.order < 0 :=
    lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hs) (by decide)
  have ho := congrArg HahnSeries.order he
  rw [HahnSeries.order_pow, nsmul_eq_mul] at ho
  have hn' : (1 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hlt := mul_lt_mul_of_neg_right hn' hneg
  rw [one_mul, ho] at hlt
  exact (lt_irrefl _ hlt)

set_option maxHeartbeats 500000 in
theorem pole_transcendental {k : Type*} [Field k] [Finite k]
    (s : LaurentSeries k) (hs : s.coeff (-1) ≠ 0) :
    Transcendental k s := by
  intro ha
  obtain ⟨n, hn, he⟩ := algebraic_power_relation ha
  exact negative_order_no_relation hs hn he

set_option maxHeartbeats 2000000 in
theorem laurent_quotient_embedding (h : (49152 : ZMod p) ≠ 0)
    (x y : LaurentSeries (ZMod (p^2))) (hx : x.coeff (-1) = 1)
    (hr : Newton.phi x y = 0) :
    ∃ G : (Polynomial (Polynomial (ZMod (p^2))) ⧸ Ideal.span {integralPhi p}) →+*
        LaurentSeries (ZMod (p^2)),
      Function.Injective G ∧
        ∀ P, G (Ideal.Quotient.mk _ P) = cuspEval HahnSeries.C x y P := by
  apply cusp_quotient_embedding h HahnSeries.C (laurentReduction p) x y _ hr laurent_annihilator
  apply pole_transcendental
  change reduceCoeff p (x.coeff (-1)) ≠ 0
  rw [hx, map_one]
  exact one_ne_zero

end Q494.PhiEisenstein
