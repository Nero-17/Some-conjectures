import Q494.WMatrixAlgebra
import Q494.WMatrixNormalize
import Q494.WMatrixRat
import Q494.WMatrixDegree
import Q494.WMatrixFrob
import Q494.WMatrixRoot

namespace Q494
open Polynomial

/-- Pineda Montoya, arXiv:2612.16252v1, row s10, (1.4), Lemma 2.0b,
Theorem 2.1 and Proposition 16.4 (16.8), in its denominator-cleared form.
G is the truncation of p times the logarithmic column. -/
def MontoyaColumns (p : ℕ) : Prop :=
  ∃ (g : ℕ → ℚ) (b : ℕ → ZMod (p^2)) (G : (ZMod (p^2))[X]),
    WMLogRec g ∧ (∀ n < p, wmRat p (g n) (b n)) ∧
    let B := ∑ n ∈ Finset.range p, monomial n (b n)
    let F := (franelA (p^2)).map (Int.castRingHom (ZMod (p^2)))
    WMColumns (X^(p^2)) (p : (ZMod (p^2))[X]) (wmA p) B
      (wmTheta p (wmA p)) (wmA p + wmTheta p B)
      F G (wmTheta p F) (p*F + wmTheta p G)
      ((wmA p).comp (X^p)) (B.comp (X^p))
      ((wmTheta p (wmA p)).comp (X^p)) ((wmA p + wmTheta p B).comp (X^p))
      (franelD X) (franelD (X^p))

private theorem wm_map_D (p : ℕ) (P : (ZMod (p^2))[X]) :
    (franelD P).map (doubleRed p) = franelD (P.map (doubleRed p)) := by
  change (Polynomial.mapRingHom (doubleRed p)) (franelD P) =
    franelD ((Polynomial.mapRingHom (doubleRed p)) P)
  simp only [franelD, map_sub, map_one, map_mul, map_ofNat, map_pow]

private theorem wm_power {K : Type*} [Field K] (p : ℕ) (ho : Odd p)
    (A W D : K[X]) :
    W^2*D-A^2*D^p = (W^2-(A*D^((p-1)/2))^2)*D := by
  have hp : D^p = (D^((p-1)/2))^2*D := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    obtain ⟨k,hk⟩ := ho
    omega
  rw [hp]
  ring

set_option maxHeartbeats 2000000 in
theorem doubleW_of_montoya (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (hm : MontoyaColumns p) : DoubleW p := by
  obtain ⟨g,b,G,hg,hb,h⟩ := hm
  rw [wm_log_unique hg] at hb
  have eqB : (∑ n ∈ Finset.range p, monomial n (b n)) = wmB p := by
    apply Finset.sum_congr rfl
    intro n hn
    have lt := Finset.mem_range.mp hn
    rw [(hb n lt).unique (wm_log_cast lt)]
  dsimp only at h
  rw [eqB] at h
  have he := wm_columns_square (p := p) (p^2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, wm_map_D, wmTheta_red, wmSigma_red, wmA_red, wmB_red,
    map_X, wm_frob] at he
  have expand (A B C E : (ZMod p)[X]) : A*(A+E)-B*C = A^2+A*E-B*C := by ring
  rw [expand, wm_power p ((Fact.out : p.Prime).odd_of_ne_two (by omega))] at he
  exact wm_root _ _ _ _ _ he (by rw [wm_D_zero]; exact one_ne_zero)
    (wm_sigma_zero p) (wm_degree p hp).2 (wm_degree p hp).1

end Q494
