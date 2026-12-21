import Paper
import Mathlib.Topology.Order.Monotone

namespace FujiiPaper
open Filter Set
open scoped Topology

private theorem oscillation_not_negative_limit {f : ℝ → ℝ} (hf : Oscillates f) :
    ¬ Tendsto f atTop atBot := by
  intro h
  obtain ⟨x, hx, hn⟩ := ((hf.1 0).and_eventually (h.eventually (eventually_lt_atBot (0:ℝ)))).exists
  exact (not_lt_of_ge hx.le) hn

/-- Identify the infimum defining the divergence threshold from the spectral
endpoint and oscillation below it. This does not require divergence above it. -/
theorem criticalOrder_eq_of_oscillation (kernel : MellinFamily) {a c : ℝ} (hc : 0 < c)
    (hos : ∀ r, 0 < r → r < c → Oscillates (race kernel a r))
    (hend : Tendsto (race kernel a c) atTop atBot) : criticalOrder kernel a = c := by
  let D := {r : ℝ | 0 < r ∧ Tendsto (race kernel a r) atTop atBot}
  have hcD : c ∈ D := ⟨hc, hend⟩
  have hl : c ∈ lowerBounds D := by
    intro r hr
    exact le_of_not_gt (fun h => oscillation_not_negative_limit (hos r hr.1 h) hr.2)
  exact le_antisymm (csInf_le ⟨c, hl⟩ hcD) (le_csInf ⟨c, hcD⟩ hl)

/-- The scale-wise inequalities are closed at their infimum. The positive
spectral threshold keeps that infimum inside the parameter domain. -/
theorem admissible_orders_eq_Ici (kernel : MellinFamily) {a c : ℝ} (hc : 0 < c)
    (hos : ∀ r, 0 < r → r < c → Oscillates (race kernel a r))
    (hex : ∃ r : ℝ, 0 < r ∧ ∀ X > 0, race kernel a r X ≤ 0)
    (hcont : ∀ X > 0, ContinuousOn (fun r => race kernel a r X) (Ioi 0))
    (hconv : ∀ r s : ℝ, 0 < r → r ≤ s → (∀ X > 0, race kernel a r X ≤ 0) →
      ∀ X > 0, race kernel a s X ≤ 0) :
    c ≤ globalOrder kernel a ∧
      {r : ℝ | 0 < r ∧ ∀ X > 0, race kernel a r X ≤ 0} = Ici (globalOrder kernel a) := by
  let A := {r : ℝ | 0 < r ∧ ∀ X > 0, race kernel a r X ≤ 0}
  have hne : A.Nonempty := hex
  have lower : c ∈ lowerBounds A := by
    intro r hr
    by_contra! h
    obtain ⟨X, hX, hp⟩ := (((hos r hr.1 h).1 0).and_eventually (eventually_gt_atTop (0:ℝ))).exists
    exact (not_lt_of_ge (hr.2 X hp)) hX
  have hg : c ≤ sInf A := le_csInf hne lower
  have hgA : sInf A ∈ A := by
    refine ⟨hc.trans_le hg, ?_⟩
    intro X hX
    have ht := ((hcont X hX _ (hc.trans_le hg)).mono (fun r (hr : r ∈ A) => hr.1)).mem_closure_image
      (csInf_mem_closure hne ⟨c, lower⟩)
    have hsub : (fun r => race kernel a r X) '' A ⊆ Iic 0 := by
      rintro _ ⟨r, hr, rfl⟩
      exact hr.2 X hX
    exact closure_minimal hsub isClosed_Iic ht
  refine ⟨hg, Set.ext (fun r => ⟨fun hr => csInf_le ⟨c, lower⟩ hr, fun hr => ?_⟩)⟩
  exact ⟨hgA.1.trans_le hr, hconv _ _ hgA.1 hr hgA.2⟩

/-- The threshold curve meets the exponential slice exactly at its critical
exponent. Right continuity suffices for the lower bound at the crossing. -/
theorem criticalOrder_at_exponential_endpoint (kernel : MellinFamily) {α : ℝ}
    (hα : 0 < α) (hslice : ExponentialSlice kernel α)
    (hcont : ContinuousWithinAt (criticalOrder kernel) (Ioi α) α)
    (hphase : ∀ a > 0, Tendsto (race kernel a 1) atTop atBot ↔ criticalOrder kernel a ≤ 1) :
    criticalOrder kernel α = 1 := by
  refine le_antisymm ((hphase α hα).mp (hslice.1 α hα le_rfl).2) ?_
  by_contra! h
  have hn := hcont.eventually (gt_mem_nhds h)
  have hr : ∀ᶠ a in 𝓝[>] α, α < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hc⟩ := (hr.and hn).exists
  exact oscillation_not_negative_limit (hslice.2 a ha)
    ((hphase a (lt_trans hα ha)).mpr hc.le)

end FujiiPaper
