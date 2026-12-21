import Q494.LocalParamActual
import Q494.ModularAtPower

namespace Q494.Modular
open Filter Topology PowerSeries Q494.ParamGerm Function Q494.Eta
set_option maxHeartbeats 3200000

theorem jet50_htreg {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    {p : ℕ} [Fact p.Prime] (t : PowerSeries ℤ) (hti : t * XCert.integralX = 1)
    (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (hz : ∀ i, z i ^ p = Periodic.qParam 1 (τ i))
    (hup : ∀ i, 0 < (τ i).im) (hnx : ∀ i, actualX (τ i) ≠ 0) :
    ((fun i => sunT sunU (τ i)), traceAtPowerHom (Fact.out : p.Prime).pos (X * t)) ∈
      ParamGerm.ring l z := by
  let q : ι → ℂ := fun i => z i ^ p
  have hp := (Fact.out : p.Prime).pos
  have hq : Tendsto q l (𝓝 0) := by
    simpa only [zero_pow hp.ne'] using h.pow p
  have hqn (i : ι) : q i ≠ 0 := pow_ne_zero _ (hn i)
  let a : ParamGerm.ring l q := ⟨_, XCert.integralX_mem hq hqn τ hz
    (fun i => (sunU_regular _ (hup i)).1)⟩
  have ha (i : ι) : eval l q i a ≠ 0 := mul_ne_zero (hqn i) (hnx i)
  have hi : expansion l q a * PowerSeries.map (Int.castRingHom ℂ) t = 1 := by
    change PowerSeries.map (Int.castRingHom ℂ) XCert.integralX * _ = 1
    rw [mul_comm, ← map_mul, hti, map_one]
  let b : ParamGerm.ring l q := ⟨_, inverse_regular a ha _ hi⟩
  have hb : ((fun i => sunT sunU (τ i)), PowerSeries.map (Int.castRingHom ℂ) (X*t)) ∈
      ParamGerm.ring l q := by
    have he : ((fun i => sunT sunU (τ i)), PowerSeries.map (Int.castRingHom ℂ) (X*t)) =
        (parameter hq * b).val := by
      apply Prod.ext
      · funext i
        change 1 / actualX (τ i) = q i * (q i * actualX (τ i))⁻¹
        rw [mul_inv_rev, one_div, mul_left_comm, mul_inv_cancel₀ (hqn i), mul_one]
      · rw [map_mul, PowerSeries.map_X]
        rfl
    rw [he]
    exact (parameter hq * b).property
  rw [traceAtPowerHom, RingHom.comp_apply, cuspSubst_apply]
  exact compose_power h id tendsto_id p hp (fun _ => rfl)
    (⟨_,hb⟩ : ParamGerm.ring l q)

end Q494.Modular
