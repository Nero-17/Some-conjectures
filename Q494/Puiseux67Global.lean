import Q494.Puiseux67Join
import Q494.Puiseux67Degree

open Polynomial Q494.PhiEisenstein
noncomputable section
namespace Q494.Puiseux67

theorem linear_has_root {K : Type*} [Field K] (A : K[X]) (d : A.natDegree = 1) :
    ∃ y : K, A.eval y = 0 := by
  have hn : A ≠ 0 := by intro e; simp [e] at d
  have hc : A.coeff 1 ≠ 0 := by
    rw [← d]
    exact leadingCoeff_ne_zero.mpr hn
  have hv (z : K) : A.eval z = A.coeff 0 + A.coeff 1 * z := by
    have he := congrArg (evalRingHom z) A.as_sum_range_C_mul_X_pow
    rw [d] at he
    simpa [Finset.sum_range_succ] using he
  refine ⟨-A.coeff 0 / A.coeff 1, ?_⟩
  rw [hv]
  field_simp
  <;> ring

variable {k : Type*} [Field k]

set_option maxHeartbeats 1000000 in
theorem exclude_global_split (h24 : (24 : k) ≠ 0)
    (x : LaurentSeries k) (hx : x.coeff (-1) = 1)
    (hbelow : ∀ n : ℤ, n < -1 → x.coeff n = 0)
    (hphi : Newton.phi x (laurentExpand 3 (by decide) x) = 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 3)
    (j : FractionRing k[X] →+* LaurentSeries k)
    (hj : j (algebraMap k[X] (FractionRing k[X]) X) = x)
    (A B : (FractionRing k[X])[X]) (da : 0 < A.natDegree) (db : 0 < B.natDegree)
    (h : Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X = A * B) : False := by
  let P : (FractionRing k[X])[X] := Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X
  obtain ⟨Q, he, dq, irr⟩ := local_cubic x hx hbelow hphi hζ
  have hm : P.map j = Newton.phi (C x) X := by
    change mapRingHom j (Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X) = _
    rw [Newton.map_phi]
    simp [hj]
  have hd : P.natDegree = 4 := by
    exact phi_degree _
  have dvd : Q ∣ P.map j := by rw [hm, he]; exact dvd_mul_left _ _
  have hr : ∃ y, P.eval y = 0 := by
    rcases linearFactor j P A B Q hd h da db dq irr dvd with ha | hb
    · obtain ⟨y, hy⟩ := linear_has_root A ha
      exact ⟨y, by unfold P; rw [h, eval_mul, hy, zero_mul]⟩
    · obtain ⟨y, hy⟩ := linear_has_root B hb
      exact ⟨y, by unfold P; rw [h, eval_mul, hy, mul_zero]⟩
  obtain ⟨y, hy⟩ := hr
  change evalRingHom y (Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X) = 0 at hy
  rw [Newton.map_phi] at hy
  apply no_rational_root h24 y
  simpa using hy

end Q494.Puiseux67


