import Q494.LocalParamGerm
import Q494.SchwarzOrdinary

namespace Q494
open Filter Topology PowerSeries ParamGerm

set_option maxHeartbeats 1800000

private theorem jet56_good {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (a : Pair ι)
    (ha : Good l z n a) (he : a.1 =ᶠ[l] f ∘ z)
    (g : ι → ℂ) (hg : g =ᶠ[l] fun i => z i * deriv f (z i)) :
    Good l z n (g, schwarzEuler a.2) := by
  induction n generalizing f a g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨ht,b,hb,hgood⟩ := ha
    have hc : center a = f 0 :=
      tendsto_nhds_unique (ht.congr' he) (hf.continuousAt.tendsto.comp hz)
    have hd : AnalyticAt ℂ (dslope f 0) 0 := by
      obtain ⟨p,hp⟩ := hf
      exact ⟨p.fslope, hp.has_fpower_series_iterate_dslope_fslope 1⟩
    have hsplit (w : ℂ) : f w = f 0 + w * dslope f 0 w := by
      by_cases hw : w = 0
      · simp [hw]
      rw [dslope_of_ne _ hw, slope_def_field, sub_zero]
      field_simp
      <;> ring
    have heb : b.1 =ᶠ[l] dslope f 0 ∘ z := by
      filter_upwards [he] with i hi
      have e : a.1 i = center a + z i * b.1 i :=
        congrArg (fun v : Pair ι => v.1 i) hb
      rw [hc, hi, Function.comp_apply, hsplit] at e
      exact mul_left_cancel₀ (hn i) (add_left_cancel e.symm)
    let r := fun i => g i / z i - b.1 i
    have hr : r =ᶠ[l] fun i => z i * deriv (dslope f 0) (z i) := by
      filter_upwards [hg, heb, hz.eventually hd.eventually_analyticAt] with i hi ei di
      have hder := ((hasDerivAt_id' (z i)).mul di.differentiableAt.hasDerivAt).const_add (f 0)
      have hfun : (fun x => f 0 + x * dslope f 0 x) = f := funext fun x => (hsplit x).symm
      change HasDerivAt (fun x => f 0 + x * dslope f 0 x) _ (z i) at hder
      rw [hfun] at hder
      unfold r
      rw [hi, ei, Function.comp_apply, hder.deriv]
      field_simp [hn i]
      <;> ring
    have hrec := ih _ hd b hgood heb r hr
    have hs : schwarzEuler a.2 = X * (b.2 + schwarzEuler b.2) := by
      have e : a.2 = PowerSeries.C (center a) + PowerSeries.X * b.2 :=
        congrArg (fun u : ParamGerm.Pair ι => u.2) hb
      rw [e]
      ext k
      cases k with
      | zero => rw [schwarzEuler_coeff, Nat.cast_zero, zero_mul, schwarz_X_zero]
      | succ k =>
        rw [schwarzEuler_coeff, map_add, coeff_succ_X_mul, coeff_succ_X_mul,
          map_add, schwarzEuler_coeff]
        simp
        <;> ring
    have hzero : center (g, schwarzEuler a.2) = 0 := by
      change constantCoeff (schwarzEuler a.2) = 0
      rw [hs, map_mul, constantCoeff_X, zero_mul]
    refine ⟨?_, b + (r, schwarzEuler b.2), ?_, good_add hgood hrec⟩
    · rw [hzero]
      have hlim := hz.mul (hf.deriv.continuousAt.tendsto.comp hz)
      rw [zero_mul] at hlim
      exact hlim.congr' hg.symm
    · rw [hzero, map_zero, zero_add]
      apply Prod.ext
      · funext i
        change g i = z i * (b.1 i + (g i / z i - b.1 i))
        field_simp [hn i]
        <;> ring
      · exact hs

theorem jet56_euler {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (S : PowerSeries ℂ)
    (hs : (f ∘ z,S) ∈ ParamGerm.ring l z) :
    ((fun i => z i * deriv f (z i)), schwarzEuler S) ∈ ParamGerm.ring l z := by
  intro n
  exact jet56_good hz hn n f hf (f ∘ z,S) (hs n) .rfl _ .rfl

end Q494
