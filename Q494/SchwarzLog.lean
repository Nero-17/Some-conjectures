import Q494.SchwarzOrdinary
import Q494.SchwarzSeries

namespace Q494
open PowerSeries
variable {K : Type*} [Field K]

noncomputable def schwarzLogL (F G : PowerSeries K) : PowerSeries K :=
  franelL schwarzEuler X G +
    (3*schwarzEuler (schwarzEuler F) -
      2*X*(18*schwarzEuler (schwarzEuler F) + 18*schwarzEuler F + 5*F) -
      4*X^2*(48*schwarzEuler (schwarzEuler F) + 96*schwarzEuler F + 47*F))

variable [CharZero K]

set_option maxHeartbeats 800000 in
theorem schwarzLogL_rec (F G : PowerSeries K) (h : schwarzLogL F G = 0) :
    (coeff 1 G + 3*coeff 1 F - 2*coeff 0 G - 10*coeff 0 F = 0) ∧
    (∀ n : ℕ,
      ((n : K)+2)^3 * coeff (n+2) G + 3*((n : K)+2)^2 * coeff (n+2) F -
      2*(2*((n : K)+2)-1)*(3*((n : K)+2)^2-3*((n : K)+2)+1) * coeff (n+1) G -
      2*(18*((n : K)+2)^2-18*((n : K)+2)+5) * coeff (n+1) F -
      4*((n : K)+1)*(4*((n : K)+2)-5)*(4*((n : K)+2)-3)*coeff n G -
      4*(48*((n : K)+2)^2-96*((n : K)+2)+47)*coeff n F = 0) := by
  unfold schwarzLogL franelL at h
  simp only [mul_assoc (2 : PowerSeries K) X, mul_assoc (4 : PowerSeries K) (X^2)] at h
  simp only [pow_two (X : PowerSeries K), mul_assoc (X : PowerSeries K) X] at h
  have h2 : (2 : PowerSeries K) = C 2 := by rw [map_ofNat]
  have h3 : (3 : PowerSeries K) = C 3 := by rw [map_ofNat]
  have h4 : (4 : PowerSeries K) = C 4 := by rw [map_ofNat]
  have h5 : (5 : PowerSeries K) = C 5 := by rw [map_ofNat]
  have h6 : (6 : PowerSeries K) = C 6 := by rw [map_ofNat]
  have h9 : (9 : PowerSeries K) = C 9 := by rw [map_ofNat]
  have h15 : (15 : PowerSeries K) = C 15 := by rw [map_ofNat]
  have h16 : (16 : PowerSeries K) = C 16 := by rw [map_ofNat]
  have h18 : (18 : PowerSeries K) = C 18 := by rw [map_ofNat]
  have h47 : (47 : PowerSeries K) = C 47 := by rw [map_ofNat]
  have h48 : (48 : PowerSeries K) = C 48 := by rw [map_ofNat]
  have h96 : (96 : PowerSeries K) = C 96 := by rw [map_ofNat]
  have e (k : ℕ) := congrArg (coeff k) h
  constructor
  · specialize e 1
    simp only [h2, h3, h4, h5, h6, h9, h15, h16, h18, h47, h48, h96,
      map_add, map_sub, map_zero, coeff_C_mul, schwarz_X_coeff, schwarz_X_zero,
      schwarzEuler_coeff, Nat.cast_zero, Nat.cast_one] at e
    linear_combination e
  · intro n
    specialize e (n+2)
    simp only [h2, h3, h4, h5, h6, h9, h15, h16, h18, h47, h48, h96,
      map_add, map_sub, map_zero, coeff_C_mul, schwarz_X_coeff, schwarz_X_zero,
      schwarzEuler_coeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at e
    linear_combination e

theorem schwarz_powerSeries_unique (F G : PowerSeries K)
    (hf : coeff 0 F = 1) (hg : coeff 0 G = 0)
    (hl : franelL schwarzEuler X F = 0) (hm : schwarzLogL F G = 0) :
    (∀ n, coeff n F = (franelFourth n : K)) ∧ (∀ n, coeff n G = (franelG n : K)) := by
  obtain ⟨a,b⟩ := schwarz_ordinary F hl
  obtain ⟨c,d⟩ := schwarzLogL_rec F G hm
  exact schwarz_series_unique (fun n => coeff n F) (fun n => coeff n G) hf hg ⟨a,c,b,d⟩

end Q494

