import Q494.PhiLocalUnits

open Polynomial

noncomputable section
namespace Q494.PhiEisenstein

abbrev Curve (p : ℕ) := (ZMod (p^2))[X][X] ⧸ Ideal.span {integralPhi p}

def curveX (p : ℕ) : Curve p := Ideal.Quotient.mk _ (C X)
def curveY (p : ℕ) : Curve p := Ideal.Quotient.mk _ X

theorem curve_relation (p : ℕ) : Newton.phi (curveX p) (curveY p) = 0 := by
  rw [curveX, curveY, ← Newton.map_phi]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def diagonal (p : ℕ) : Curve p →+* ZMod (p^2) :=
  Ideal.Quotient.lift _ (cuspEval (RingHom.id _) 36 36) (by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, integralPhi, Newton.map_phi]
    simp only [cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]
    unfold Newton.phi
    ring)

theorem diagonal_X (p : ℕ) : diagonal p (curveX p) = 36 := by
  change cuspEval (RingHom.id (ZMod (p^2))) 36 36 (C X) = 36
  simp only [cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]

theorem diagonal_Y (p : ℕ) : diagonal p (curveY p) = 36 := by
  change cuspEval (RingHom.id (ZMod (p^2))) 36 36 X = 36
  simp only [cuspEval, coe_eval₂RingHom, eval₂_X]

def denoms (p : ℕ) : Submonoid (Curve p) where
  carrier := {a | IsUnit (diagonal p a)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change IsUnit (diagonal p a) at ha
    change IsUnit (diagonal p b) at hb
    change IsUnit (diagonal p (a * b))
    rw [map_mul]
    exact ha.mul hb

abbrev LocalCurve (p : ℕ) :=
  @Localization (Curve p) (inferInstance : CommMonoid (Curve p)) (denoms p)

def localX (p : ℕ) : LocalCurve p := algebraMap (Curve p) (LocalCurve p) (curveX p)
def localY (p : ℕ) : LocalCurve p := algebraMap (Curve p) (LocalCurve p) (curveY p)

def diagonalLocal (p : ℕ) : LocalCurve p →+* ZMod (p^2) :=
  IsLocalization.lift (fun a : denoms p => show IsUnit (diagonal p a) from a.property)

theorem diagonalLocal_X (p : ℕ) : diagonalLocal p (localX p) = 36 := by
  rw [diagonalLocal, localX, IsLocalization.lift_eq, diagonal_X]

theorem diagonalLocal_Y (p : ℕ) : diagonalLocal p (localY p) = 36 := by
  rw [diagonalLocal, localY, IsLocalization.lift_eq, diagonal_Y]

theorem local_relation (p : ℕ) : Newton.phi (localX p) (localY p) = 0 := by
  rw [localX, localY, ← Newton.map_phi, curve_relation, map_zero]

theorem local_unit_of_diagonal (p : ℕ) (a : Curve p) (ha : IsUnit (diagonal p a)) :
    IsUnit (algebraMap (Curve p) (LocalCurve p) a) :=
  IsLocalization.map_units (LocalCurve p) (⟨a, ha⟩ : denoms p)

set_option maxHeartbeats 1200000 in
theorem local_embedding {p : ℕ} [Fact p.Prime] (h : (49152 : ZMod p) ≠ 0)
    (x y : LaurentSeries (ZMod (p^2))) (hx : x.coeff (-1) = 1)
    (hr : Newton.phi x y = 0) :
    ∃ G : LocalCurve p →+* LaurentSeries (ZMod (p^2)),
      Function.Injective G ∧ G (localX p) = x ∧ G (localY p) = y := by
  obtain ⟨F, hi, he⟩ := laurent_quotient_embedding h x y hx hr
  have hu : ∀ a : denoms p, IsUnit (F a) :=
    fun a => diagonal_unit_to_laurent (diagonal p) F hi a.property
  refine ⟨IsLocalization.lift hu, ?_, ?_, ?_⟩
  · rw [IsLocalization.lift_injective_iff]
    intro a b
    constructor
    · intro hab
      have hz := congrArg (IsLocalization.lift hu : LocalCurve p →+* _) hab
      rwa [IsLocalization.lift_eq, IsLocalization.lift_eq] at hz
    · intro hab
      rw [hi hab]
  · rw [localX, IsLocalization.lift_eq, curveX, he]
    simp only [cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]
  · rw [localY, IsLocalization.lift_eq, curveY, he]
    simp only [cuspEval, coe_eval₂RingHom, eval₂_X]

end Q494.PhiEisenstein
