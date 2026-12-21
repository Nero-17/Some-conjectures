import Q494.PhiInject

open Polynomial

noncomputable section
namespace Q494.PhiEisenstein

variable {p : ℕ} [Fact p.Prime] {L S : Type*} [Field L] [Algebra (ZMod p) L] [CommRing S]

theorem field_kernel (h : (49152 : ZMod p) ≠ 0) {x y : L}
    (hx : Transcendental (ZMod p) x) (hr : Newton.phi x y = 0)
    (P : (ZMod p)[X][X]) (he : substitute (ZMod p) x y P = 0) :
    original (ZMod p) ∣ P := by
  have hn : original (ZMod p) ≠ 1 := by
    intro heq
    have hd := original_degree (ZMod p)
    rw [heq, natDegree_one] at hd
    contradiction
  apply (modByMonic_eq_zero_iff_dvd (original_monic (ZMod p))).mp
  apply remainder_eq_zero h hx hr
  · rw [← original_degree (ZMod p)]
    exact natDegree_modByMonic_lt P (original_monic _) hn
  · rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, substitute_original, hr,
      zero_mul, he, sub_zero]
    exact original_monic _

def reduceCoeff (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) _

def reduceBoth (p : ℕ) : (ZMod (p^2))[X][X] →+* (ZMod p)[X][X] :=
  mapRingHom (mapRingHom (reduceCoeff p))

def integralPhi (p : ℕ) : (ZMod (p^2))[X][X] := Newton.phi (C X) X

theorem reduce_phi : reduceBoth p (integralPhi p) = original (ZMod p) := by
  rw [integralPhi, original, Newton.map_phi]
  change Newton.phi ((C X).map (mapRingHom (reduceCoeff p)))
    (X.map (mapRingHom (reduceCoeff p))) = _
  rw [map_C, map_X]
  change Newton.phi (C (X.map (reduceCoeff p))) X = _
  rw [map_X]

theorem reduce_dvd {P : (ZMod (p^2))[X][X]} (hz : reduceBoth p P = 0) :
    (p : (ZMod (p^2))[X][X]) ∣ P := by
  rw [← map_natCast (C : (ZMod (p^2))[X] →+* (ZMod (p^2))[X][X]), C_dvd_iff_dvd_coeff]
  intro i
  rw [← map_natCast (C : ZMod (p^2) →+* (ZMod (p^2))[X]), C_dvd_iff_dvd_coeff]
  intro j
  change P.map (mapRingHom (reduceCoeff p)) = 0 at hz
  have hi := congrArg (fun Q : (ZMod p)[X][X] => Q.coeff i) hz
  simp only [coeff_map, coeff_zero] at hi
  change (P.coeff i).map (reduceCoeff p) = 0 at hi
  have hj := congrArg (fun Q : (ZMod p)[X] => Q.coeff j) hi
  simp only [coeff_map, coeff_zero] at hj
  generalize (P.coeff i).coeff j = a at hj ⊢
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at hj
  obtain ⟨n, hn⟩ := hj
  exact ⟨n, by rw [← ZMod.natCast_zmod_val a, hn, Nat.cast_mul]⟩

theorem reduce_surjective : Function.Surjective (reduceBoth p) := by
  apply Polynomial.map_surjective
  apply Polynomial.map_surjective
  exact ZMod.castHom_surjective _

set_option maxHeartbeats 1500000 in
theorem reduce_substitution (F : (ZMod (p^2))[X][X] →+* S) (r : S →+* L) :
    r.comp F =
      (substitute (ZMod p) (r (F (C X))) (r (F X))).comp (reduceBoth p) := by
  apply Polynomial.ringHom_ext
  · have hi : (r.comp F).comp C =
        ((substitute (ZMod p) (r (F (C X))) (r (F X))).comp (reduceBoth p)).comp C := by
      apply Polynomial.ringHom_ext
      · intro a
        rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
      · simp only [RingHom.comp_apply]
        have hc : reduceBoth p (C X) = C X := by
          change (C X).map (mapRingHom (reduceCoeff p)) = _
          rw [map_C]
          change C (X.map (reduceCoeff p)) = _
          rw [map_X]
        rw [hc]
        unfold substitute
        simp
    exact fun a => RingHom.congr_fun hi a
  · simp only [RingHom.comp_apply]
    have hx : reduceBoth p X = X := Polynomial.map_X _
    rw [hx]
    unfold substitute
    simp

set_option maxHeartbeats 2000000 in
theorem lifted_kernel (h : (49152 : ZMod p) ≠ 0)
    (F : (ZMod (p^2))[X][X] →+* S) (r : S →+* L)
    (hx : Transcendental (ZMod p) (r (F (C X))))
    (hr : Newton.phi (F (C X)) (F X) = 0)
    (ha : ∀ s : S, (p : S) * s = 0 → r s = 0) :
    RingHom.ker F = Ideal.span {integralPhi p} := by
  have hphi : F (integralPhi p) = 0 := by rw [integralPhi, Newton.map_phi, hr]
  have step (P : (ZMod (p^2))[X][X]) (hz : r (F P) = 0) :
      ∃ A B, P = integralPhi p * A + (p : (ZMod (p^2))[X][X]) * B := by
    change (r.comp F) P = 0 at hz
    rw [reduce_substitution F r, RingHom.comp_apply] at hz
    have hxy : Newton.phi (r (F (C X))) (r (F X)) = 0 := by
      rw [← Newton.map_phi, hr, map_zero]
    obtain ⟨Q, hQ⟩ := field_kernel h hx hxy _ hz
    obtain ⟨A, hA⟩ := reduce_surjective Q
    have hd : reduceBoth p (P - integralPhi p * A) = 0 := by
      rw [map_sub, map_mul, reduce_phi, hA, hQ, sub_self]
    obtain ⟨B, hB⟩ := reduce_dvd hd
    exact ⟨A, B, by rw [← hB]; ring⟩
  ext P
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro he
    obtain ⟨A, B, hB⟩ := step P (by rw [he, map_zero])
    rw [hB, map_add, map_mul, hphi, zero_mul, zero_add, map_mul, map_natCast] at he
    obtain ⟨D, E, hE⟩ := step B (ha _ he)
    have hp : (p : (ZMod (p^2))[X][X])^2 = 0 := by
      rw [← Nat.cast_pow, ← map_natCast (C : (ZMod (p^2))[X] →+* (ZMod (p^2))[X][X]),
        ← map_natCast (C : ZMod (p^2) →+* (ZMod (p^2))[X]), ZMod.natCast_self,
        map_zero, map_zero]
    refine ⟨A + p * D, ?_⟩
    rw [hB, hE]
    linear_combination E * hp
  · rintro ⟨Q, rfl⟩
    rw [map_mul, hphi, zero_mul]

def cuspEval (f : ZMod (p^2) →+* S) (x y : S) : (ZMod (p^2))[X][X] →+* S :=
  eval₂RingHom (eval₂RingHom f x) y

set_option maxHeartbeats 1500000 in
theorem cusp_quotient_embedding (h : (49152 : ZMod p) ≠ 0)
    (f : ZMod (p^2) →+* S) (r : S →+* L) (x y : S)
    (hx : Transcendental (ZMod p) (r x)) (hr : Newton.phi x y = 0)
    (ha : ∀ s : S, (p : S) * s = 0 → r s = 0) :
    ∃ G : ((ZMod (p^2))[X][X] ⧸ Ideal.span {integralPhi p}) →+* S,
      Function.Injective G ∧ ∀ P, G (Ideal.Quotient.mk _ P) = cuspEval f x y P := by
  have hX : cuspEval f x y (C X) = x := by
    simp only [cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hY : cuspEval f x y X = y := eval₂_X _ _
  have hk := lifted_kernel h (cuspEval f x y) r (by rwa [hX]) (by rwa [hX, hY]) ha
  have hz : ∀ P ∈ Ideal.span {integralPhi p}, cuspEval f x y P = 0 := by
    intro P hP
    rw [← hk] at hP
    exact hP
  exact ⟨Ideal.Quotient.lift _ _ hz, (Ideal.injective_lift_iff hz).mpr hk, fun _ => rfl⟩

end Q494.PhiEisenstein
