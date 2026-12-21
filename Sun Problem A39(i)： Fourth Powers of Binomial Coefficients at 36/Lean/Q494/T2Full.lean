import Mathlib
import Q494.T2
namespace Q494

theorem weighted_inert_join {p : ℕ} {m : ℕ}
    (weights : Fin m → ℤ) (localError : Fin m → ℤ)
    (hlocal : ∀ i, (p : ℤ) ∣ localError i) :
    (p : ℤ) ∣ ∑ i, weights i * localError i := by
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (hlocal i) _

theorem global_inert_bracket
    {p : ℕ} {A thetaB B4 chi : ℤ} {m : ℕ}
    (weights : Fin m → ℤ) (localError : Fin m → ℤ)
    (hA : (p : ℤ)^2 ∣ A) (hB4 : (p : ℤ) ∣ B4)
    (htransport : A + thetaB + B4 - (-chi) =
      ∑ i, weights i * localError i)
    (hlocal : ∀ i, (p : ℤ) ∣ localError i) :
    Congruent (p : ℤ) (A + thetaB + B4) (-chi) := by
  unfold Congruent
  have hs : (p : ℤ) ∣ ∑ i, weights i * localError i :=
    weighted_inert_join weights localError hlocal
  rw [htransport]
  exact hs

end Q494

namespace Q494

/-- Minimal transport lemma. The divisibility conclusion uses only the transport identity and local divisibility.
The paper-side hypotheses `hA` and `hB4` belong to the construction of `htransport`; they are not needed after that identity is established. -/
theorem global_inert_bracket_minimal
    {p : ℕ} {A thetaB B4 chi : ℤ} {m : ℕ}
    (weights : Fin m → ℤ) (localError : Fin m → ℤ)
    (htransport : A + thetaB + B4 - (-chi) =
      ∑ i, weights i * localError i)
    (hlocal : ∀ i, (p : ℤ) ∣ localError i) :
    Congruent (p : ℤ) (A + thetaB + B4) (-chi) := by
  unfold Congruent
  have hs : (p : ℤ) ∣ ∑ i, weights i * localError i :=
    weighted_inert_join weights localError hlocal
  rw [htransport]
  exact hs

end Q494

namespace Q494

/-- The purely algebraic terminal step of the paper's weighted reflection
formula. The transport and Jacobi arguments are separate upstream obligations. -/
theorem weighted_reflection_terminal
    {p : ℤ} {A thetaA B thetaB B4 V chi s10 : ℤ}
    (hp : p ≠ 0)
    (hweighted : p^2 ∣ (4 * thetaA + A) - p * (A + thetaB + B4))
    (hbracket : p ∣ (A + thetaB + B4) - chi)
    (hB4 : 4 * B4 = B)
    (href2 : V = -(4 * thetaA + A) + p * (4 * thetaB + B) + 4 * p * A + 4 * p * s10) :
    p^2 ∣ V - p * (3 * chi + 4 * s10) := by
  rcases hbracket with ⟨k, hk⟩
  have hmain : p^2 ∣ 3 * p * ((A + thetaB + B4) - chi) := by
    refine ⟨3 * k, ?_⟩
    rw [hk]
    ring
  have hneg : p^2 ∣ -((4 * thetaA + A) - p * (A + thetaB + B4)) :=
    dvd_neg.mpr hweighted
  have hsum := dvd_add hneg hmain
  rw [href2] at *
  convert hsum using 1
  rw [← hB4]
  ring

end Q494
