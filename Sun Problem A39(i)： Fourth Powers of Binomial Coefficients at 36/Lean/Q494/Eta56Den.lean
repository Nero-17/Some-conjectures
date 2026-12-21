import Q494.LocalParamIntegralX
import Q494.Theta24ExprBase

namespace Q494.Modular
open Filter Topology Function Q494.ParamGerm Q494.Eta.XCert
set_option maxHeartbeats 3000000

theorem theta24B_germ :
    ((fun z => theta24B (Periodic.qParam 1 z)), PowerSeries.map (Int.castRingHom ℂ) etaB) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  have h : Tendsto q l (𝓝 0) :=
    (Periodic.qParam_tendsto (zero_lt_one : (0 : ℝ) < 1)).mono_right nhdsWithin_le_nhds
  have hn (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _
  let e (m : ℕ) (hm : 0 < m) : ParamGerm.ring l q := ⟨_, euler_mem h hn m hm⟩
  let b := (e 5 (by decide) * e 10 (by decide)) ^ 2
  have he : ((fun z => theta24B (q z)), PowerSeries.map (Int.castRingHom ℂ) etaB) =
      b.val := by
    apply Prod.ext
    · funext z
      change theta24B (q z) = eval l q z b
      simp only [theta24B, b, map_pow, map_mul]
      rfl
    · change PowerSeries.map (Int.castRingHom ℂ) etaB = expansion l q b
      simp only [etaB, b, map_pow, map_mul]
      rfl
  exact he.symm ▸ b.property

end Q494.Modular
