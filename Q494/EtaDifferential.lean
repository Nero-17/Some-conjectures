import Mathlib

namespace Q494.Eta

noncomputable section

variable {K : Type*} [NontriviallyNormedField K]

def etaParameter (u : K) : K := 1 / (u + 6 + 25 / u)

def etaRoot (u : K) : K := etaParameter u * (u - 25 / u)

theorem etaRoot_sq {u : K} (hu : u ≠ 0) (hx : u + 6 + 25 / u ≠ 0) :
    (1 - 16 * etaParameter u) * (1 + 4 * etaParameter u) = etaRoot u ^ 2 := by
  have he : (u - 25 / u)^2 = (u + 6 + 25 / u - 16) * (u + 6 + 25 / u + 4) := by
    field_simp <;> ring
  unfold etaRoot etaParameter
  rw [mul_pow, he]
  generalize u + 6 + 25 / u = x at hx ⊢
  field_simp <;> ring

theorem etaRoot_at_cusp {u : K} (hu : u ≠ 0) (hx : u + 6 + 25 / u ≠ 0) :
    etaRoot u = (1 - 25 * (1 / u) ^ 2) / (1 + 6 * (1 / u) + 25 * (1 / u) ^ 2) := by
  have h : 1 + 6 * (1 / u) + 25 * (1 / u) ^ 2 = (u + 6 + 25 / u) / u := by
    field_simp <;> ring
  rw [h]
  unfold etaRoot etaParameter
  field_simp <;> ring

theorem etaRoot_normalized :
    (1 - 25 * (0 : K) ^ 2) / (1 + 6 * (0 : K) + 25 * (0 : K) ^ 2) = 1 := by
  simp

theorem etaParameter_log_deriv {u : K → K} {q du : K}
    (hd : HasDerivAt u du q) (hu : u q ≠ 0) (hx : u q + 6 + 25 / u q ≠ 0) :
    q * deriv (fun z => etaParameter (u z)) q / etaParameter (u q) =
      (-(q * du / u q)) * etaRoot (u q) := by
  have h := (hasDerivAt_const q (1 : K)).div
    ((hd.add_const 6).add ((hasDerivAt_const q (25 : K)).div hd hu)) hx
  unfold etaRoot etaParameter
  have he : deriv (fun z => 1 / (u z + 6 + 25 / u z)) q =
      (0 * (u q + 6 + 25 / u q) - 1 * (du + (0 * u q - 25 * du) / u q ^ 2)) /
        (u q + 6 + 25 / u q) ^ 2 := h.deriv
  rw [he]
  generalize u q + 6 + 25 / u q = x at hx ⊢
  field_simp <;> ring

theorem etaTheta_inversion [CharZero K] {u : K → K} {q du : K}
    (hd : HasDerivAt u du q) (hu : u q ≠ 0) :
    -(q * deriv (fun z => 25 / u z) q / (25 / u q)) = -(-(q * du / u q)) := by
  have he : deriv (fun z => 25 / u z) q = (0 * u q - 25 * du) / u q ^ 2 :=
    ((hasDerivAt_const q (25 : K)).div hd hu).deriv
  rw [he]
  field_simp
  <;> ring

theorem etaTheta_slash [CharZero K] {u w : K → K} {z dw : K}
    (hw : HasDerivAt w dw z) (hz : DifferentiableAt K u z)
    (hwz : DifferentiableAt K u (w z)) (hu : u z ≠ 0)
    (he : ∀ x, u (w x) = 25 / u x) :
    -(deriv u (w z) / u (w z)) * dw = -(-(deriv u z / u z)) := by
  have h := hwz.hasDerivAt.comp z hw
  rw [show u ∘ w = fun x => 25 / u x from funext he] at h
  have hd := h.unique ((hasDerivAt_const z (25 : K)).div hz.hasDerivAt hu)
  rw [he z, neg_mul, div_mul_eq_mul_div, hd]
  field_simp
  <;> ring

end
end Q494.Eta
