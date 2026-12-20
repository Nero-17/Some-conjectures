import Mathlib

open Filter Topology

noncomputable section
namespace Q494

def thetaAnalytic : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun {f g} hf hg => (show AnalyticAt ℂ f 0 from hf).add hg
  neg_mem' := fun {f} hf => (show AnalyticAt ℂ f 0 from hf).neg
  mul_mem' := fun {f g} hf hg => (show AnalyticAt ℂ f 0 from hf).mul hg

def thetaQ : thetaAnalytic := ⟨id, analyticAt_id⟩

@[simp] theorem thetaQ_apply (q : ℂ) : thetaQ.val q = q := rfl

abbrev ThetaJet := thetaAnalytic ⧸ Ideal.span ({thetaQ^19} : Set thetaAnalytic)

def thetaJet : thetaAnalytic →+* ThetaJet :=
  Ideal.Quotient.mk (Ideal.span ({thetaQ^19} : Set thetaAnalytic))

theorem thetaJet_nil : thetaJet thetaQ ^ 19 = 0 := by
  rw [← map_pow, thetaJet]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem thetaJet_factor {f g : thetaAnalytic} (h : thetaJet f = thetaJet g) :
    ∃ b : thetaAnalytic, ∀ q : ℂ, f.val q - g.val q = q^19 * b.val q := by
  have he : thetaJet (f-g) = 0 := by rw [map_sub, h, sub_self]
  unfold thetaJet at he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  refine ⟨b, fun q => ?_⟩
  have eq := congrArg (fun a : thetaAnalytic => a.val q) hb
  exact eq

theorem thetaJet_limit {f g : thetaAnalytic} (h : thetaJet f = thetaJet g) :
    Tendsto (fun q : ℂ => (f.val q - g.val q) / q^18) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨b, hb⟩ := thetaJet_factor h
  have ha : AnalyticAt ℂ b.val 0 := b.property
  have ht : Tendsto (fun q : ℂ => q * b.val q) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using
      (show Tendsto (fun q : ℂ => q) (𝓝 0) (𝓝 0) from tendsto_id).mul
        ha.continuousAt.tendsto
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := hq
  rw [hb, eq_div_iff (pow_ne_zero 18 hn)]
  ring

end Q494
