import Q494.Puiseux67Actual

open Polynomial Q494.Eta
noncomputable section
namespace Q494.Puiseux67
variable (k : Type*) [Field k] [IsAlgClosed k]
set_option maxHeartbeats 400000

def etaConst : k →+* LaurentSeries k :=
  (algebraMap (PowerSeries k) (LaurentSeries k)).comp PowerSeries.C

def etaEval : k[X] →+* LaurentSeries k := eval₂RingHom (etaConst k) (etaLaurent k)

theorem etaEval_C (a : k) : etaEval k (C a) = etaConst k a := by
  change eval₂ (etaConst k) (etaLaurent k) (C a) = _
  rw [eval₂_C]

theorem etaEval_X : etaEval k X = etaLaurent k := by
  change eval₂ (etaConst k) (etaLaurent k) X = _
  rw [eval₂_X]

theorem eta_nonconstant (a : k) : etaLaurent k ≠ etaConst k a := by
  intro he
  have hh := eta_lead k
  rw [he] at hh
  change ((PowerSeries.C a : PowerSeries k) : LaurentSeries k).coeff (-1) = 1 at hh
  simp [PowerSeries.coeff_coe] at hh

theorem eta_eval_nonzero (P : k[X]) (hp : P ≠ 0) : etaEval k P ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero hd
    have hn : P.coeff 0 ≠ 0 := by
      intro e
      exact hp (hc.trans (by rw [e, map_zero]))
    rw [hc, etaEval_C]
    exact (_root_.map_ne_zero _).mpr hn
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (by first | exact hd | exact fun e => hd (by unfold Polynomial.natDegree; rw [e]; rfl))
  obtain ⟨Q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hn : Q ≠ 0 := by intro e; simp [hq,e] at hp
  have hlt : Q.natDegree < P.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero a) hn, natDegree_X_sub_C]
    omega
  rw [hq, map_mul, map_sub, etaEval_X, etaEval_C]
  exact mul_ne_zero (sub_ne_zero.mpr (eta_nonconstant k a)) (eta_eval_nonzero Q hn)
termination_by P.natDegree

theorem eta_global (h24 : (24 : k) ≠ 0)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 3)
    (A B : (FractionRing k[X])[X]) (da : 0 < A.natDegree) (db : 0 < B.natDegree)
    (hf : Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X = A * B) : False := by
  let f : k[X] →+* LaurentSeries k := etaEval k
  have hi : Function.Injective f := by
    intro a b hab
    by_contra hn
    apply eta_eval_nonzero k (a-b) (sub_ne_zero.mpr hn)
    change f (a-b) = 0
    rw [map_sub, hab, sub_self]
  let j : FractionRing k[X] →+* LaurentSeries k := IsFractionRing.lift hi
  have hj : j (algebraMap k[X] (FractionRing k[X]) X) = etaLaurent k := by
    exact (IsFractionRing.lift_algebraMap hi X).trans (etaEval_X _)
  exact exclude_global_split h24 _ (eta_lead k) (eta_below k) (eta_phi k h) hζ j hj A B da db hf

end Q494.Puiseux67



