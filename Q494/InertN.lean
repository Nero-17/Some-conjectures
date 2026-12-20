import Q494.SunInvH
import Q494.T1InertSpecialize

namespace Q494.Modular
open Q494.Eta Filter Topology
noncomputable section

def inertSunTerm (k n : ℕ) (z : ℂ) : ℂ :=
  if actualX z = 0 then
    limUnder (𝓝[≠] z) (fun w => sunTheta sunU w ^ k / actualX w ^ n)
  else sunTheta sunU z ^ k / actualX z ^ n

def inertSunN (p : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (3*(p-1)/4+1),
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℂ)^4) * inertSunTerm (p-1) n z

theorem inertSunN_eq (p : ℕ) {z : ℂ} (hx : actualX z ≠ 0) :
    inertSunN p z = sunTheta sunU z ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (sunT sunU z) := by
  unfold inertSunN inertFranelValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [inertSunTerm, if_neg hx, show sunT sunU z = 1 / actualX z from rfl,
    div_pow, one_pow, div_eq_mul_inv, div_eq_mul_inv]
  ring

set_option maxHeartbeats 1200000 in
theorem inertSunTerm_analytic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (k n : ℕ) (hn : 4*n ≤ 3*k)
    {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (inertSunTerm k n) z := by
  have hf := actualX_analytic hz
  have hg := sunTheta_analytic hz
  by_cases hx : actualX z = 0
  · obtain ⟨h4,h3⟩ := sun_order_zero h hz hx
    obtain ⟨a,ha,haz,hfa⟩ := hf.analyticOrderAt_eq_natCast.mp
      (show analyticOrderAt actualX z = ((4 : ℕ) : ENat) by simpa using h4)
    obtain ⟨b,hb,_,hgb⟩ := hg.analyticOrderAt_eq_natCast.mp
      (show analyticOrderAt (sunTheta sunU) z = ((3 : ℕ) : ENat) by simpa using h3)
    let F := fun w : ℂ => (w-z)^(3*k-4*n) * (b w ^ k / a w ^ n)
    have hF : AnalyticAt ℂ F z :=
      ((analyticAt_id.sub analyticAt_const).pow _).mul
        ((hb.pow k).div (ha.pow n) (pow_ne_zero _ haz))
    have he : ∀ᶠ w in 𝓝 z, w ≠ z → actualX w ≠ 0 ∧
        F w = sunTheta sunU w ^ k / actualX w ^ n := by
      filter_upwards [hfa,hgb,ha.continuousAt.eventually_ne haz] with w hw hv haw
      intro hwz
      have hd := sub_ne_zero.mpr hwz
      rw [hw,hv,smul_eq_mul,smul_eq_mul]
      refine ⟨mul_ne_zero (pow_ne_zero _ hd) haw, ?_⟩
      unfold F
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show 3*k = 4*n + (3*k-4*n) by omega, pow_add, mul_assoc,
        mul_div_mul_left _ _ (pow_ne_zero _ hd), mul_div_assoc, Nat.add_sub_cancel_left]
    apply hF.congr
    filter_upwards [he] with w hw
    by_cases hwz : w = z
    · subst w
      rw [inertSunTerm, if_pos hx]
      have ht : Tendsto (fun u => sunTheta sunU u ^ k / actualX u ^ n)
          (𝓝[≠] z) (𝓝 (F z)) := by
        apply (hF.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.congr'
        filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with u hu huz using (hu huz).2
      exact ht.limUnder_eq.symm
    · rw [inertSunTerm, if_neg (hw hwz).1]
      exact (hw hwz).2
  · apply ((hg.pow k).div (hf.pow n) (pow_ne_zero _ hx)).congr
    filter_upwards [hf.continuousAt.eventually_ne hx] with w hw
    rw [inertSunTerm, if_neg hw, Pi.div_apply, Pi.pow_apply, Pi.pow_apply]

theorem inertSunN_analytic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (p : ℕ) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (inertSunN p) z := by
  let c := fun n : ℕ => ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ)^4
  suffices ∀ m : ℕ, m ≤ 3*(p-1)/4+1 → AnalyticAt ℂ (fun w =>
      ∑ n ∈ Finset.range m, c n *
        inertSunTerm (p-1) n w) z from this _ le_rfl
  intro m
  induction m with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; exact analyticAt_const
  | succ m ih =>
    intro hm
    simp only [Finset.sum_range_succ]
    exact (ih (by omega)).add (analyticAt_const.mul
      (inertSunTerm_analytic h (p-1) m (by omega) hz))

end
end Q494.Modular
