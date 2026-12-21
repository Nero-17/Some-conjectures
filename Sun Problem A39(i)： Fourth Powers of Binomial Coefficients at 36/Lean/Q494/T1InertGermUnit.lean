import Q494.LocalParamGermJoin

namespace Q494.ParamGerm
open Filter Topology PowerSeries

variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}

set_option maxHeartbeats 1600000 in
theorem inverse_mem {a b : Pair ι} (ha : a ∈ ring l z) (hab : a*b = 1) :
    b ∈ ring l z := by
  have hc := congrArg center hab
  rw [map_mul, map_one] at hc
  have hn := left_ne_zero_of_mul_eq_one hc
  have hd : center b = (center a)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [hc, mul_inv_cancel₀ hn]
  have ht : Tendsto b.1 l (𝓝 (center b)) := by
    have ha1 : Good l z 1 a := ha 1
    have he : b.1 = fun i => (a.1 i)⁻¹ := by
      funext i
      have h : a.1 i * b.1 i = 1 := congrArg (fun p : Pair ι => p.1 i) hab
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
      rw [h, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h)]
    rw [he, hd]
    exact ha1.1.inv₀ hn
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    have ha' : Good l z (n+1) a := ha _
    obtain ⟨_,c,he,hs⟩ := ha'
    refine ⟨ht, -(const ι (center b) * (c*b)), ?_,
      good_neg (good_mul (good_const _ _ _ _) (good_mul hs ih))⟩
    have hconst : const ι (center b) * const ι (center a) = 1 := by
      rw [← map_mul, mul_comm, hc, map_one]
    calc
      b = (const ι (center b) * const ι (center a)) * b := by rw [hconst, one_mul]
      _ = const ι (center b) * ((a - coordinate z * c) * b) := by
        rw [show a - coordinate z * c = const ι (center a) from sub_eq_of_eq_add he, mul_assoc]
      _ = _ := by rw [sub_mul, hab]; ring

theorem inverse_regular (a : ring l z)
    (hn : ∀ i, eval l z i a ≠ 0) (U : PowerSeries ℂ)
    (hu : expansion l z a * U = 1) :
    ((fun i => (eval l z i a)⁻¹),U) ∈ ring l z := by
  apply inverse_mem a.property
  apply Prod.ext
  · funext i
    exact mul_inv_cancel₀ (hn i)
  · exact hu

end Q494.ParamGerm
