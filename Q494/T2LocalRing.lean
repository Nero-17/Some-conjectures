import Mathlib

namespace Q494

/- Algebraic core of the local Newton calculation. The geometric objects
   (Phi, its localization, and the evaluation map) are intentionally kept as
   explicit hypotheses. These lemmas prove the p-adic divisibility used by
   the Taylor and square-root remainders without defining a target error. -/

theorem newton_linearization_mod_sq {p n u d q : ℤ}
    (hn : n = u * d + p^2 * q) :
    p^2 ∣ n - u * d := by
  rw [hn]
  refine ⟨q, ?_⟩
  ring

theorem square_of_p_multiple {p d : ℤ} (hd : p ∣ d) : p^2 ∣ d^2 := by
  rcases hd with ⟨k, hk⟩
  refine ⟨k^2, ?_⟩
  rw [hk]
  ring

theorem newton_taylor_remainder_mod_sq {p delta c : ℤ}
    (hdelta : p ∣ delta) : p^2 ∣ c * delta^2 := by
  exact dvd_mul_of_dvd_right (square_of_p_multiple hdelta) c

theorem sqrt_first_order_remainder_mod_sq {p z c : ℤ}
    (hz : p ∣ z) : p^2 ∣ c * z^2 := by
  exact dvd_mul_of_dvd_right (square_of_p_multiple hz) c

theorem one_add_p_multiple_sq_mod_sq {p z : ℤ} :
    p^2 ∣ (1 + p * z)^2 - (1 + 2 * p * z) := by
  refine ⟨z^2, ?_⟩
  ring

theorem scaled_one_add_p_multiple_sq_mod_sq {p z J : ℤ} :
    p^2 ∣ (J * (1 + p * z))^2 - J^2 * (1 + 2 * p * z) := by
  refine ⟨J^2 * z^2, ?_⟩
  ring

theorem r_square_first_order_from_factorization {p z J R : ℤ}
    (hR : R = J * (1 + p * z)) :
    p^2 ∣ R^2 - J^2 * (1 + 2 * p * z) := by
  rw [hR]
  exact scaled_one_add_p_multiple_sq_mod_sq

theorem local_error_sum_mod_p {p : ℤ} {m : ℕ}
    (e : Fin m → ℤ) (he : ∀ i, p ∣ e i) (w : Fin m → ℤ) :
    p ∣ ∑ i, w i * e i := by
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (he i) _

theorem local_error_components_mod_p {p : ℤ} {m : ℕ}
    (dwork newton sqrt : Fin m → ℤ)
    (hdwork : ∀ i, p ∣ dwork i)
    (hnewton : ∀ i, p ∣ newton i)
    (hsqrt : ∀ i, p ∣ sqrt i)
    (weights : Fin m → ℤ) :
    p ∣ ∑ i, weights i * (dwork i + newton i + sqrt i) := by
  apply Finset.dvd_sum
  intro i hi
  have hsum : p ∣ dwork i + newton i + sqrt i :=
    dvd_add (dvd_add (hdwork i) (hnewton i)) (hsqrt i)
  exact dvd_mul_of_dvd_right hsum _

theorem local_error_components_mod_p_sq {p : ℤ} {m : ℕ}
    (dwork newton sqrt : Fin m → ℤ)
    (hdwork : ∀ i, p ∣ dwork i)
    (hnewton : ∀ i, p^2 ∣ newton i)
    (hsqrt : ∀ i, p^2 ∣ sqrt i)
    (weights : Fin m → ℤ) :
    p ∣ ∑ i, weights i * (dwork i + newton i + sqrt i) := by
  have hp_sq : p ∣ p^2 := by
    refine ⟨p, ?_⟩
    ring
  apply local_error_components_mod_p dwork newton sqrt hdwork
    (fun i => dvd_trans hp_sq (hnewton i))
    (fun i => dvd_trans hp_sq (hsqrt i)) weights

theorem local_error_three_components_mod_p {p : ℤ} {m : ℕ}
    (ed en es : Fin m → ℤ)
    (hed : ∀ i, p ∣ ed i) (hen : ∀ i, p ∣ en i)
    (hes : ∀ i, p ∣ es i) (weights : Fin m → ℤ) :
    p ∣ ∑ i, weights i * (ed i + en i + es i) := by
  apply Finset.dvd_sum
  intro i hi
  have hsum : p ∣ ed i + en i + es i :=
    dvd_add (dvd_add (hed i) (hen i)) (hes i)
  exact dvd_mul_of_dvd_right hsum _
end Q494

