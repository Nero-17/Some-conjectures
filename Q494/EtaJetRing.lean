import Mathlib

namespace Q494.Eta
open Filter Topology
noncomputable section

-- Only continuity at the origin is needed for the scaled remainder.
def analyticRing : Subring (ℂ → ℂ) where
  carrier := {f | ContinuousAt f 0}
  zero_mem' := continuousAt_const
  one_mem' := continuousAt_const
  add_mem' := by
    intro f g hf hg
    exact ContinuousAt.add hf hg
  mul_mem' := by
    intro f g hf hg
    exact ContinuousAt.mul hf hg
  neg_mem' := by
    intro f hf
    exact ContinuousAt.neg hf

def coord : analyticRing := ⟨id, continuousAt_id⟩

def constPoint (a : ℂ) : analyticRing := ⟨fun _ => a, continuousAt_const⟩

def evalPoint (x : ℂ) : analyticRing →+* ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem evalPoint_coord (x : ℂ) : evalPoint x coord = x := rfl

@[simp] theorem evalPoint_constPoint (x a : ℂ) :
    evalPoint x (constPoint a) = a := rfl

def jetMap : analyticRing →+* (analyticRing ⧸ Ideal.span {coord ^ 13}) :=
  Ideal.Quotient.mk _

theorem jetMap_hz : jetMap coord ^ 13 = 0 := by
  rw [← map_pow, jetMap, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem jetMap_hker (r : analyticRing) (hr : jetMap r = 0) : coord ^ 13 ∣ r := by
  rw [jetMap, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr
  exact hr

theorem evalPoint_reg (r : analyticRing) :
    ∃ v, Tendsto (fun i => evalPoint i r) (𝓝[≠] (0 : ℂ)) (𝓝 v) := by
  have h : ContinuousAt r.val 0 := r.property
  exact ⟨r.val 0, h.tendsto.mono_left nhdsWithin_le_nhds⟩

theorem evalPoint_h0 :
    Tendsto (fun i => evalPoint i coord) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem evalPoint_hn : ∀ᶠ i in 𝓝[≠] (0 : ℂ), evalPoint i coord ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with i hi
  exact hi

end
end Q494.Eta
