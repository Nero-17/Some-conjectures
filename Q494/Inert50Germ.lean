import Q494.InertNLimit
import Q494.T1InertGermN
import Q494.T1InertGermBranch

namespace Q494.Modular
open Filter Topology Function Q494.Eta Q494.Eta.XCert

theorem inertSunN_mem (p : ℕ) (B u : PowerSeries ℤ)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    (inertSunN p, PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  refine ParamGerm.inert_N_mem_eventually p B u _ _ _ hΘ ht ?_
    (fun z => Complex.exp_ne_zero _)
  have hq : Tendsto (fun z : ℂ => Periodic.qParam 1 z)
      (comap Complex.im atTop) (𝓝 0) := by
    have h := inert_q_tendsto.pow 31
    rw [zero_pow (by decide : (31 : ℕ) ≠ 0)] at h
    apply h.congr'
    exact Eventually.of_forall fun z => (inertQ_pow31 z).symm
  have hx := sunX_limit (fun z : ℂ => z) hq
  filter_upwards [hx.eventually_ne one_ne_zero] with z hz
  exact inertSunN_eq p (right_ne_zero_of_mul hz)

theorem inertSunN_branch_mem (p : ℕ) (B u : PowerSeries ℤ)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (i : Option (ZMod 31)) :
    ((fun w : ℂ => inertSunN p (fracAct (hecke 31 i) w)),
      inertBranch31 (Periodic.qParam 1 (1/31)) i (PowerSeries.map (Int.castRingHom ℂ)
        (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u)))) ∈
      ParamGerm.ring (comap Complex.im atTop) (fun w => Periodic.qParam 1 (w/31)) :=
  inert_branch_mem (τ := fun w : ℂ => w) inert_q_tendsto i (inert_cusp_tendsto i)
    (inertSunN p) _ (inertSunN_mem p B u hΘ ht)

end Q494.Modular
