import ShiftRectangle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Set Complex MeasureTheory
namespace FujiiPaper

private theorem edge_log {l h : ℝ} {c d p k : ℂ}
    (hcut : ∀ t ∈ uIcc l h, k*(c+t*d-p) ∈ slitPlane) :
    d*(∫ t : ℝ in l..h, (c+t*d-p)⁻¹) =
      log (k*(c+h*d-p)) - log (k*(c+l*d-p)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hn := slitPlane_ne_zero (hcut t ht)
    have harg : c+(t:ℂ)*d-p ≠ 0 := fun he => hn (by rw [he,mul_zero])
    have he := (Complex.hasDerivAt_log (hcut t ht)).comp (t:ℂ)
      (((((hasDerivAt_id (t:ℂ)).mul_const d).const_add c).sub_const p).const_mul k)
    convert he.comp_ofReal using 1
    simp only [one_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq, Function.comp_apply]
    have hk : k ≠ 0 := left_ne_zero_of_mul hn
    rw [mul_inv_rev]
    field_simp [hk, harg] <;> ring
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht he
    exact slitPlane_ne_zero (hcut t ht) (by rw [he,mul_zero])

/-- The positively oriented rectangular integral of a simple pole in its
interior. Vertical edges include their complex tangent factor. -/
theorem rectangle_simple_pole (p : ℂ) {l h b t : ℝ} (hl : l < p.re) (hh : p.re < h)
    (hb : b < p.im) (ht : p.im < t) :
    (∫ x : ℝ in l..h, ((b:ℂ)*I+x*1-p)⁻¹) - (∫ x : ℝ in l..h, ((t:ℂ)*I+x*1-p)⁻¹) +
    I*(∫ v : ℝ in b..t, ((h:ℂ)+v*I-p)⁻¹) - I*(∫ v : ℝ in b..t, ((l:ℂ)+v*I-p)⁻¹) =
      2*(Real.pi:ℂ)*I := by
  have hor (v : ℝ) (hv : v ≠ p.im) := edge_log (l := l) (h := h) (p := p)
    (c := (v:ℂ)*I) (d := 1) (k := 1) (fun x _ => by
      apply Or.inr
      simpa [Complex.mul_im] using sub_ne_zero.mpr hv)
  have vr := edge_log (l := b) (h := t) (p := p) (c := (h:ℂ)) (d := I)
    (k := 1) (fun x _ => by
      apply Or.inl
      simpa [Complex.mul_re] using sub_pos.mpr hh)
  have vl := edge_log (l := b) (h := t) (p := p) (c := (l:ℂ)) (d := I)
    (k := -1) (fun x _ => by
      apply Or.inl
      simpa [Complex.mul_re] using sub_pos.mpr hl)
  have bot := hor b hb.ne
  have top := hor t ht.ne'
  simp only [one_mul,mul_one,neg_one_mul] at bot top vr vl ⊢
  rw [bot,top,vr,vl]
  let L := (l:ℂ)+b*I-p
  let U := (l:ℂ)+t*I-p
  have hL : L.im < 0 := by simpa [L,Complex.mul_im] using sub_neg.mpr hb
  have hU : 0 < U.im := by simpa [U,Complex.mul_im] using sub_pos.mpr ht
  have eL : log (-L) = log L + (Real.pi:ℂ)*I := by
    apply Complex.ext <;> simp [log_re,log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg hL]
  have eU : log (-U) = log U - (Real.pi:ℂ)*I := by
    apply Complex.ext <;> simp [log_re,log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hU]
  change _ - _ + _ - (log (-U)-log (-L)) = _
  rw [eU,eL]
  dsimp [U,L]
  simp only [add_comm ((b:ℂ)*I),add_comm ((t:ℂ)*I)]
  ring

noncomputable def rectBoundary (l h b t : ℝ) (f : ℂ → ℂ) : ℂ :=
    (∫ x : ℝ in l..h, f (x+b*I)) - (∫ x : ℝ in l..h, f (x+t*I)) +
      I*(∫ v : ℝ in b..t, f (h+v*I)) - I*(∫ v : ℝ in b..t, f (l+v*I))

theorem rectBoundary_simple_pole (p : ℂ) {l h b t : ℝ} (hl : l < p.re) (hh : p.re < h)
    (hb : b < p.im) (ht : p.im < t) :
    rectBoundary l h b t (fun z => (z-p)⁻¹) = 2*(Real.pi:ℂ)*I := by
  simpa only [rectBoundary,mul_one,add_comm ((b:ℂ)*I),add_comm ((t:ℂ)*I)] using
    rectangle_simple_pole p hl hh hb ht

theorem rectBoundary_finite_poles (S : Finset ℂ) (A : ℂ → ℂ) {l h b t : ℝ}
    (hS : ∀ p ∈ S, l < p.re ∧ p.re < h ∧ b < p.im ∧ p.im < t) :
    rectBoundary l h b t (fun z => ∑ p ∈ S, A p/(z-p)) =
      (2*(Real.pi:ℂ)*I)*∑ p ∈ S, A p := by
  classical
  have edge (c d : ℂ) (v w : ℝ) (hn : ∀ p ∈ S, ∀ x : ℝ, c+x*d ≠ p) :
      (∫ x : ℝ in v..w, ∑ p ∈ S, A p/(c+x*d-p)) =
        ∑ p ∈ S, A p*(∫ x : ℝ in v..w, (c+x*d-p)⁻¹) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_finset_sum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro p hp
      apply Continuous.intervalIntegrable
      apply continuous_const.mul
      exact Continuous.inv₀ (by fun_prop) (fun x => sub_ne_zero.mpr (hn p hp x))
  have hor (v : ℝ) (hv : ∀ p ∈ S, v ≠ p.im) := edge ((v:ℂ)*I) 1 l h (fun p hp x he =>
    hv p hp (by simpa [Complex.mul_im] using congrArg Complex.im he))
  have ver (v : ℝ) (hv : ∀ p ∈ S, v ≠ p.re) := edge (v:ℂ) I b t (fun p hp x he =>
    hv p hp (by simpa [Complex.mul_re] using congrArg Complex.re he))
  have B := hor b (fun p hp => (hS p hp).2.2.1.ne)
  have T := hor t (fun p hp => (hS p hp).2.2.2.ne')
  have L := ver l (fun p hp => (hS p hp).1.ne)
  have H := ver h (fun p hp => (hS p hp).2.1.ne')
  simp only [mul_one,add_comm ((b:ℂ)*I),add_comm ((t:ℂ)*I)] at B T
  rw [rectBoundary,B,T,H,L,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have e := rectBoundary_simple_pole p (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1 (hS p hp).2.2.2
  rw [← e,rectBoundary]
  ring

end FujiiPaper
