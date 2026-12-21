import SpectralContact
import OrderThresholds

open Set Filter
open scoped Topology
namespace FujiiPaper
noncomputable section

private theorem maximum_nonpos_of_divergence (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : Tendsto (race kernel a r) atTop atBot) :
    betaProfileMaximum kernel a r ≤ 0 := by
  by_contra! h
  obtain ⟨X,hX,hX'⟩ := (((race_oscillates_of_maximum_pos kernel hRH ha hr h).1 0).and_eventually
    (hd.eventually (eventually_lt_atBot (0:ℝ)))).exists
  exact (not_lt_of_ge hX.le) hX'

/-- Strictly on either side of the arithmetic infimum the sign of the
spectral maximum, and hence the behaviour of the prime sum, is determined. -/
theorem race_on_open_sides_of_criticalOrder (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (r < criticalOrder kernel a →
      0 < betaProfileMaximum kernel a r ∧ Oscillates (race kernel a r)) ∧
    (criticalOrder kernel a < r →
      betaProfileMaximum kernel a r < 0 ∧ Tendsto (race kernel a r) atTop atBot) := by
  let D := {s : ℝ | 0 < s ∧ Tendsto (race kernel a s) atTop atBot}
  have hb : BddBelow D := ⟨0,fun _ h => h.1.le⟩
  constructor
  · intro h
    suffices hp : 0 < betaProfileMaximum kernel a r from
      ⟨hp,race_oscillates_of_maximum_pos kernel hRH ha hr hp⟩
    by_contra! hn
    obtain ⟨s,hrs,hsc⟩ := exists_between h
    have hs := hr.trans hrs
    have hd : s ∈ D := ⟨hs,race_atBot_of_maximum_neg kernel hRH ha hs
      (betaProfileMaximum_strict_after kernel ha hr hrs hn)⟩
    exact (not_lt_of_ge (csInf_le hb hd)) hsc
  · intro h
    have he : ∃ s ∈ D, s < r := by
      by_contra! hh
      exact (not_lt_of_ge (le_csInf (criticalOrder_set_nonempty kernel hRH ha) hh)) h
    obtain ⟨s,hs,hsr⟩ := he
    have hn := betaProfileMaximum_strict_after kernel ha hs.1 hsr
      (maximum_nonpos_of_divergence kernel hRH ha hs.1 hs.2)
    exact ⟨hn,race_atBot_of_maximum_neg kernel hRH ha hr hn⟩

theorem criticalOrder_eq_of_spectral_zero (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hz : betaProfileMaximum kernel a r = 0) :
    criticalOrder kernel a = r := by
  have h := race_on_open_sides_of_criticalOrder kernel hRH ha hr
  rcases lt_trichotomy (criticalOrder kernel a) r with he | he | he
  · exact False.elim ((h.2 he).1.ne hz)
  · exact he
  · exact False.elim ((h.1 he).1.ne hz.symm)

/-- At every positive arithmetic threshold the leading spectral maximum vanishes. -/
theorem betaProfileMaximum_zero_iff_criticalOrder (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    betaProfileMaximum kernel a r = 0 ↔ criticalOrder kernel a = r := by
  refine ⟨criticalOrder_eq_of_spectral_zero kernel hRH ha hr,?_⟩
  intro he
  have hc := (betaProfileMaximum_continuous_order kernel ha).continuousAt
    (isOpen_Ioi.mem_nhds hr)
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hrs : r < s := hs
    exact (((race_on_open_sides_of_criticalOrder kernel hRH ha (hr.trans hrs)).2
      (he.trans_lt hrs)).1).le
  · apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] r ≤ 𝓝 r))
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with s hs hp
    exact (((race_on_open_sides_of_criticalOrder kernel hRH ha hp).1
      (show s < criticalOrder kernel a by simpa [he] using hs)).1).le

end
end FujiiPaper
