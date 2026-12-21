import FractionalConvolution
import PositiveMode

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

private theorem kernel_order_continuous_box (kernel : MellinFamily) {a l u x : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hx : 0 < x) :
    Continuous (fun r : Icc l u => kernel.K a r x) := by
  obtain ⟨B,hB,hbound⟩ := kernel_vertical_weight_box kernel ha le_rfl (r₁ := u) hl zero_lt_one
  let z := fun t : ℝ => (1:ℂ)+(t:ℂ)*I
  let M := fun (r : Icc l u) t => mellin (fun v => (kernel.K a r v:ℂ)) (z t)
  let f := fun (r : Icc l u) t => (x:ℂ)^(-z t)*M r t
  have hz (t : ℝ) : (z t).re = 1 := by simp [z,Complex.mul_re]
  have hc (t : ℝ) : Continuous (fun r : Icc l u => f r t) := by
    obtain ⟨w,_,hw⟩ := kernel_branch_at kernel ha (z := z t) (by rw [hz]; norm_num)
    have he : (fun r : Icc l u => M r t) = fun r => Complex.exp ((r.val:ℂ)*w) :=
      funext fun r => hw r (hl.trans_le r.property.1)
    dsimp only [f]
    simp_rw [congrFun he]
    fun_prop
  have hi : Continuous (fun r : Icc l u => ∫ t : ℝ, f r t) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun t : ℝ => (x⁻¹*B)*(1+t^2)⁻¹)
    · apply Eventually.of_forall
      intro q
      have hM : Integrable (M q) := kernel_vertical_integrable kernel ha (hl.trans_le q.property.1) zero_lt_one
      apply AEStronglyMeasurable.mul _ hM.1
      apply Continuous.aestronglyMeasurable
      dsimp [z]
      fun_prop (disch := exact Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    · apply Eventually.of_forall
      intro q
      apply Eventually.of_forall
      intro t
      have hb := hbound a ⟨le_rfl,le_rfl⟩ q q.property t
      rw [Complex.mk_eq_add_mul_I] at hb
      change (1+t^2)*(2+|t|)*‖M q t‖ ≤ B at hb
      have h : ‖M q t‖ ≤ B*(1+t^2)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
        calc
          _ = (1+t^2)*1*‖M q t‖ := by ring
          _ ≤ (1+t^2)*(2+|t|)*‖M q t‖ := by gcongr; linarith [abs_nonneg t]
          _ ≤ _ := hb
      simp only [f,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.neg_re,hz,Real.rpow_neg_one]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hx.le)
    · exact integrable_inv_one_add_sq.const_mul _
    · exact Eventually.of_forall fun t => (hc t).continuousAt.tendsto
  have he (r : Icc l u) : (kernel.K a r x:ℂ) = (1/(2*Real.pi):ℝ) • ∫ t : ℝ, f r t := by
    simpa [f,z,M] using kernel_scaled_inversion kernel (σ := 1) 0 ha (hl.trans_le r.property.1) zero_lt_one hx
  have hcomplex : Continuous (fun r : Icc l u => (kernel.K a r x:ℂ)) :=
    (hi.const_smul (1/(2*Real.pi):ℝ)).congr fun r => (he r).symm
  exact Complex.continuous_re.comp hcomplex

theorem race_continuous_order (kernel : MellinFamily) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    ContinuousOn (fun r => race kernel a r X) (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  let J := Icc (r/2) (2*r)
  obtain ⟨C,_,hb⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := 2*r) (half_pos hr') (show (0:ℝ)<2 by norm_num)
  have hc (d : ℕ) : Continuous (fun s : J => ∑' p : {p : ℕ // p.Prime ∧ p % 4 = d}, kernel.K a s ((p.val:ℝ)/X)) := by
    let P := {p : ℕ // p.Prime ∧ p % 4 = d}
    have hp (p : P) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
    have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C*X^2)).subtype
      {p : ℕ | p.Prime ∧ p % 4 = d}
    apply continuous_tsum (fun p => kernel_order_continuous_box kernel ha (half_pos hr') (div_pos (hp p) hX)) hs
    intro p s
    have h := hb a ⟨le_rfl,le_rfl⟩ s s.property ((p.val:ℝ)/X) 0 (div_pos (hp p) hX)
    simp only [neg_zero,Real.exp_zero,mul_one,mul_zero,Complex.norm_real,
      Real.rpow_neg (div_nonneg (hp p).le hX.le),Real.rpow_two] at h
    exact h.trans_eq (by change C * (((p.val:ℝ)/X)^2)⁻¹ = C*X^2*(1/(p.val:ℝ)^2); field_simp)
  have hJ : ContinuousOn (fun s => race kernel a s X) J :=
    continuousOn_iff_continuous_restrict.mpr ((hc 1).sub (hc 3))
  exact (hJ.continuousAt (Icc_mem_nhds (by linarith : r/2 < r) (by linarith))).continuousWithinAt

/-- If a single order is nonpositive at all scales, every positive order
at or above the arithmetic global infimum has that property, including
the infimum itself whenever it is positive. -/
theorem all_scale_nonpositive_iff_globalOrder_le (kernel : MellinFamily) {a : ℝ}
    (ha : 0 < a) (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0)
    {r : ℝ} (hr : 0 < r) :
    (∀ X > 0, race kernel a r X ≤ 0) ↔ globalOrder kernel a ≤ r := by
  let A := {s : ℝ | 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0}
  have hb : BddBelow A := ⟨0,fun _ h => h.1.le⟩
  constructor
  · intro h
    exact csInf_le hb (show r ∈ A from ⟨hr,h⟩)
  · intro hg
    rcases hg.eq_or_lt with he | hlt
    · intro X hX
      have ht := ((race_continuous_order kernel ha hX r hr).mono (fun s (hs : s ∈ A) => hs.1)).mem_closure_image
        (show r ∈ closure A from he ▸ csInf_mem_closure (show A.Nonempty from hex) hb)
      exact closure_minimal (show (fun s => race kernel a s X) '' A ⊆ Iic 0 by
        rintro _ ⟨s,hs,rfl⟩; exact hs.2 X hX) isClosed_Iic ht
    · have hs : ∃ s ∈ A, s < r := by
        by_contra! h
        exact hlt.not_ge (le_csInf (show A.Nonempty from hex) h)
      obtain ⟨s,hs,hsr⟩ := hs
      exact global_sign_persists kernel ha hs.1 hsr.le hs.2

theorem criticalOrder_le_globalOrder (kernel : MellinFamily) (hRH : BetaCriticalLine) {a : ℝ}
    (ha : 0 < a) (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0) :
    criticalOrder kernel a ≤ globalOrder kernel a := by
  apply le_csInf hex
  intro r hr
  by_contra! h
  obtain ⟨X,hpos,hX⟩ := ((((race_on_open_sides_of_criticalOrder kernel hRH ha hr.1).1 h).2.1 0).and_eventually
    (eventually_gt_atTop (0:ℝ))).exists
  exact hpos.not_ge (hr.2 X hX)

theorem admissible_orders_closed_ray_of_zero (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a : ℝ} (ha : 0 < a) (ρ : CriticalBetaZero)
    (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0) :
    0 < criticalOrder kernel a ∧ criticalOrder kernel a ≤ globalOrder kernel a ∧
      {r : ℝ | 0 < r ∧ ∀ X > 0, race kernel a r X ≤ 0} = Ici (globalOrder kernel a) := by
  have hc := criticalOrder_pos_of_zero kernel hRH ha ρ
  have hg := criticalOrder_le_globalOrder kernel hRH ha hex
  refine ⟨hc,hg,Set.ext fun r => ⟨fun hr => (all_scale_nonpositive_iff_globalOrder_le kernel ha hex hr.1).mp hr.2,?_⟩⟩
  intro hr
  have hp := (hc.trans_le hg).trans_le hr
  exact ⟨hp,(all_scale_nonpositive_iff_globalOrder_le kernel ha hex hp).mpr hr⟩

end
end FujiiPaper
