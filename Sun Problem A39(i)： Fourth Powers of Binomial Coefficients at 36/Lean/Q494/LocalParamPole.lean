import Q494.LocalParamMeromorphic

noncomputable section
namespace Q494.ParamGerm
open Filter Topology PowerSeries
variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

theorem pole (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (n : ℕ) (f : ι → ℂ) (A : PowerSeries ℂ)
    (hf : ((fun i => z i ^ n * f i), A) ∈ ring l z) :
    ∃ a : D h, (∀ i, ev h hn i a = f i) ∧ G (X^n) * F h a = G A := by
  let u : ring l z := ⟨_,hf⟩
  have hu : IsUnit (includeReg h (parameter h ^ n)) :=
    IsLocalization.map_units (D h)
      (⟨parameter h ^ n, n, rfl⟩ : Submonoid.powers (parameter h))
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  refine ⟨b * includeReg h u,?_,?_⟩
  · intro i
    have he := congrArg (ev h hn i) hb
    rw [map_mul, ev_reg, map_pow, map_one] at he
    change z i ^ n * ev h hn i b = 1 at he
    rw [map_mul, ev_reg]
    change ev h hn i b * (z i ^ n * f i) = f i
    rw [← mul_assoc, mul_comm _ (z i ^ n), he, one_mul]
  · have he := congrArg (F h) hb
    rw [map_mul, F_reg, map_pow (expansion l z), map_one] at he
    change G (X^n) * F h b = 1 at he
    rw [map_mul, ← mul_assoc, he, one_mul, F_reg]
    rfl

theorem holomorphic (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (f : ι → ℂ) (A : PowerSeries ℂ) (hf : (f,A) ∈ ring l z) :
    ∃ a : D h, (∀ i, ev h hn i a = f i) ∧ F h a = G A :=
  ⟨includeReg h ⟨_,hf⟩,fun i => ev_reg h hn i _,F_reg h _⟩

end Q494.ParamGerm
