import InfiniteShift

open Set Complex MeasureTheory
namespace FujiiPaper

noncomputable def kernelZeroTerm (kernel : MellinFamily) (a r u y : ℝ) (ρ : ℂ) : ℂ :=
  -(betaMultiplicity ρ : ℂ) * (mellin (fun t => (kernel.K a r t : ℂ)) (ρ-u) *
    Complex.exp ((ρ-u)*y))

/-- An absolute bound for every finite selection of zeros in a unit window,
with the exact multiplicity and the actual transform at the shifted zero. -/
theorem kernel_zero_window_bound (kernel : MellinFamily) {a r u : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hu : u < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (S : Finset ℂ),
      (∀ ρ ∈ S, ρ.re = 1/2 ∧ |ρ.im-T| ≤ 1) →
      ∑ ρ ∈ S, ‖kernelZeroTerm kernel a r u y ρ‖ ≤ C/(2+|T|)^2 := by
  let x := 1/2-u
  have hx : 0 < x := sub_pos.mpr hu
  obtain ⟨B,hB,hcount⟩ := beta_local_zero_count
  obtain ⟨D,hD,hm⟩ := mellin_rapid_decay_box 3 hx le_rfl ha le_rfl (r₁ := r) hr
  let E := (Real.Gamma (x/a)/a)^r
  have hE : 0 < E := Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hx ha)) ha) _
  let A := 64*max E D*Real.exp (x*y)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*B,mul_pos hA hB,fun T S hS => ?_⟩
  let h := 2+|T|
  have hh : 0 < h := by dsimp [h]; linarith [abs_nonneg T]
  have hpoint (ρ : ℂ) (hp : ρ ∈ S) :
      ‖kernelZeroTerm kernel a r u y ρ‖ ≤ (A/h^3)*(betaMultiplicity ρ : ℝ) := by
    obtain ⟨hx',hw⟩ := hS ρ hp
    have hre : (ρ-(u:ℂ)).re = x := by simp [x,hx']
    have him : (ρ-(u:ℂ)).im = ρ.im := by simp
    let M := mellin (fun t => (kernel.K a r t : ℂ)) (ρ-u)
    have hT := abs_add_le (T-ρ.im) ρ.im
    rw [sub_add_cancel,abs_sub_comm T ρ.im] at hT
    have hM : h^3*‖M‖ ≤ 64*max E D := by
      by_cases hl : 1 ≤ |ρ.im|
      · obtain ⟨w,he,hv⟩ := kernel_branch_at kernel ha (z := ρ-u) (hre ▸ hx)
        have hk := hm (ρ-u) a r w hre.ge hre.le le_rfl le_rfl le_rfl le_rfl (him ▸ hl) he
        rw [← hv r hr,him] at hk
        have hc : h ≤ 4*|ρ.im| := by dsimp [h]; linarith
        calc
          _ ≤ (4*|ρ.im|)^3*‖M‖ := by gcongr
          _ = 64*(|ρ.im|^3*‖M‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hk.trans (le_max_right E D)) (by norm_num)
      · have hc : h ≤ 4 := by dsimp [h]; linarith
        have hk := kernel_mellin_norm_bound kernel ha hr (z := ρ-u) (hre ▸ hx)
        rw [hre] at hk
        calc
          _ ≤ (4:ℝ)^3*‖M‖ := by gcongr
          _ ≤ 64*max E D := by simpa only [show (4:ℝ)^3=64 by norm_num] using mul_le_mul_of_nonneg_left (hk.trans (le_max_left E D)) (show (0:ℝ) ≤ 64 by norm_num)
    rw [kernelZeroTerm,norm_mul,norm_neg,Complex.norm_natCast,norm_mul,Complex.norm_exp]
    rw [show ((ρ-(u:ℂ))*(y:ℂ)).re = x*y by simp [Complex.mul_re,hre]]
    have hg : ‖M‖ ≤ (64*max E D)/h^3 := (le_div_iff₀ (pow_pos hh _)).mpr (by linarith only [hM])
    calc
      _ ≤ (betaMultiplicity ρ : ℝ)*(((64*max E D)/h^3)*Real.exp (x*y)) := by
        gcongr
      _ = _ := by dsimp only [A]; ring
  have hb := hcount T S (fun ρ hp => ⟨(hS ρ hp).1.ge,by linarith [(hS ρ hp).1],(hS ρ hp).2⟩)
  push_cast at hb
  calc
    _ ≤ ∑ ρ ∈ S, (A/h^3)*(betaMultiplicity ρ : ℝ) := Finset.sum_le_sum hpoint
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (A/h^3)*(B*h) := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hh).trans (by linarith)) hB.le)) (by positivity)
    _ = _ := by change _ = A*B/h^2; field_simp <;> ring

private theorem summable_of_zero_window_bound (g : ℂ → ℝ) (hg : ∀ z, 0 ≤ g z)
    {C : ℝ} (hC : 0 < C) (h : ∀ (T : ℝ) (S : Finset ℂ),
      (∀ ρ ∈ S, ρ.re = 1/2 ∧ |ρ.im-T| ≤ 1) → ∑ ρ ∈ S, g ρ ≤ C/(2+|T|)^2) :
    Summable (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => g ρ.val) := by
  classical
  let major := fun j : ℤ => C/(2+|(j:ℝ)|)^2
  have hp : Summable (fun n : ℕ => 1/|(n:ℝ)+2|^(2:ℝ)) :=
    (Real.summable_one_div_nat_add_rpow ..).mpr (by norm_num)
  have hs : Summable major := by
    apply Summable.of_nat_of_neg
    all_goals
      apply (hp.mul_left C).congr
      intro n
      simp [major,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2),abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
        Real.rpow_two,div_eq_mul_inv,add_comm]
  let idx := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => ⌊ρ.val.im⌋
  apply summable_of_sum_le (fun (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) => hg ρ.val) (c := ∑' j, major j)
  intro S
  have hf (j : ℤ) :
      ∑ ρ ∈ S.filter (fun ρ => idx ρ = j), g ρ.val ≤ major j := by
    let F := S.filter (fun ρ => idx ρ = j)
    have hh := h (j:ℝ) (F.image Subtype.val) (fun z hz => by
      obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hz
      have he := (Finset.mem_filter.mp hρ).2
      change ⌊ρ.val.im⌋ = j at he
      refine ⟨ρ.property.1,?_⟩
      rw [← he,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one ρ.val.im])
    rw [Finset.sum_image (fun x _ z _ he => Subtype.ext he)] at hh
    exact hh
  calc
    _ = ∑ j ∈ S.image idx, ∑ ρ ∈ S.filter (fun ρ => idx ρ = j), g ρ.val :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem idx) _).symm
    _ ≤ ∑ j ∈ S.image idx, major j := Finset.sum_le_sum (fun j _ => hf j)
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => by dsimp [major]; positivity)

/-- Absolute summability over all distinct critical-line zeros. Multiplicity
is incorporated in each term; no ordering of ordinates is imposed. -/
theorem kernel_zero_series_absolute (kernel : MellinFamily) {a r u : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hu : u < 1/2) :
    Summable (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
      ‖kernelZeroTerm kernel a r u y ρ‖) := by
  classical
  obtain ⟨C,hC,h⟩ := kernel_zero_window_bound kernel y ha hr hu
  exact summable_of_zero_window_bound _ (fun _ => norm_nonneg _) hC h

/-- The zero multiplicities have a summable cubic height weight. -/
theorem beta_zero_height_summable :
    Summable (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
      (betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3) := by
  obtain ⟨B,hB,hcount⟩ := beta_local_zero_count
  apply summable_of_zero_window_bound (fun z => (betaMultiplicity z : ℝ)/(2+|z.im|)^3)
    (fun _ => by positivity) (C := 8*B) (by positivity)
  intro T S hS
  have hT : 0 < 2+|T| := by positivity
  have hb := hcount T S (fun ρ hp => ⟨(hS ρ hp).1.ge,by linarith [(hS ρ hp).1],(hS ρ hp).2⟩)
  push_cast at hb
  calc
    _ ≤ ∑ ρ ∈ S, (8/(2+|T|)^3)*(betaMultiplicity ρ : ℝ) := by
      apply Finset.sum_le_sum
      intro ρ hp
      have hw := abs_add_le (T-ρ.im) ρ.im
      rw [sub_add_cancel,abs_sub_comm T ρ.im] at hw
      have hh : 2+|T| ≤ 2*(2+|ρ.im|) := by linarith [(hS ρ hp).2,abs_nonneg ρ.im]
      have hh' := pow_le_pow_left₀ hT.le hh 3
      rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      calc
        _ ≤ (betaMultiplicity ρ : ℝ)*(2*(2+|ρ.im|))^3 := mul_le_mul_of_nonneg_left hh' (by positivity)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (8/(2+|T|)^3)*(B*(2+|T|)) := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hT).trans (by linarith)) hB.le)) (by positivity)
    _ = _ := by field_simp <;> ring

/-- The shifted residue terms admit one summable majorant for every
shift in the integration interval, after removing the exact real exponential. -/
theorem kernel_zero_uniform_majorant (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ g : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} → ℝ, Summable g ∧
      ∀ ρ u y, u ∈ Icc (0:ℝ) (1/8) →
      ‖kernelZeroTerm kernel a r u y ρ.val‖ ≤ g ρ * Real.exp ((1/2-u)*y) := by
  obtain ⟨D,hD,hm⟩ := mellin_rapid_decay_box 3 (l := 3/8) (u := 1/2) (by norm_num) (by norm_num) ha le_rfl (r₁ := r) hr
  obtain ⟨E,hE,he⟩ := scaled_gamma_strip 0 (l := 3/8) (u := 1/2) (by norm_num) (by norm_num) ha le_rfl
  let C := 27 * max D (E^r)
  refine ⟨fun ρ => C*((betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3), beta_zero_height_summable.mul_left C,?_⟩
  intro ρ u y hu
  let z := ρ.val-(u:ℂ)
  have hre : z.re = 1/2-u := by simp [z,ρ.property.1]
  have him : z.im = ρ.val.im := by simp [z]
  have hl : 3/8 ≤ z.re := by rw [hre]; linarith [hu.2]
  have hh : z.re ≤ 1/2 := by rw [hre]; linarith [hu.1]
  obtain ⟨w,hw,hv⟩ := kernel_branch_at kernel ha (z := z) (by linarith)
  let M := mellin (fun t => (kernel.K a r t : ℂ)) z
  have hweight : (2+|z.im|)^3*‖M‖ ≤ C := by
    by_cases h : 1 ≤ |z.im|
    · have hb := hm z a r w hl hh le_rfl le_rfl le_rfl le_rfl h hw
      rw [← hv r hr] at hb
      calc
        _ ≤ (3*|z.im|)^3*‖M‖ := by gcongr; linarith
        _ = 27*(|z.im|^3*‖M‖) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_left (hb.trans (le_max_left ..)) (by norm_num)
    · have hb := he z a hl hh le_rfl le_rfl
      simp only [pow_zero,one_mul] at hb
      have hnorm : ‖M‖ ≤ E^r := by
        rw [show M = _ from hv r hr,mellin_lift_norm r w,hw]
        exact Real.rpow_le_rpow (norm_nonneg _) hb hr.le
      calc
        _ ≤ (3:ℝ)^3*‖M‖ := by gcongr; linarith
        _ ≤ C := by simpa only [show (3:ℝ)^3=27 by norm_num] using mul_le_mul_of_nonneg_left (hnorm.trans (le_max_right D _)) (by norm_num : (0:ℝ)≤27)
  have hb : ‖M‖ ≤ C/(2+|ρ.val.im|)^3 := (le_div_iff₀ (by positivity)).mpr (by rw [← him]; linarith only [hweight,mul_comm ‖M‖ ((2+|z.im|)^3)])
  rw [kernelZeroTerm,norm_mul,norm_neg,Complex.norm_natCast,norm_mul,Complex.norm_exp]
  change _ * (‖M‖ * Real.exp (z*(y:ℂ)).re) ≤ _
  rw [show (z*(y:ℂ)).re = (1/2-u)*y by simp [Complex.mul_re,hre]]
  calc
    _ ≤ (betaMultiplicity ρ.val : ℝ)*(C/(2+|ρ.val.im|)^3 * Real.exp ((1/2-u)*y)) := by gcongr
    _ = _ := by ring

/-- Integrating the residue sum is equivalent to integrating each actual
zero contribution before summation. -/
theorem integral_zero_series_eq (kernel : MellinFamily) {a r y : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hy : 0 ≤ y) :
    (∫ u in Ioc (0:ℝ) (1/8), ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
      kernelZeroTerm kernel a r u y ρ.val) =
    ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
      ∫ u in Ioc (0:ℝ) (1/8), kernelZeroTerm kernel a r u y ρ.val := by
  haveI : Countable {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} := by
    have h := beta_zero_height_summable.countable_support
    have hpos (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) : 0 < (betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3 := by
      have hn := (betaMultiplicity_pos_iff ρ.val).mpr ρ.property.2
      positivity
    have hu : Function.support (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => (betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3) = univ :=
      eq_univ_of_forall (fun ρ => (hpos ρ).ne')
    rw [hu] at h
    exact countable_univ_iff.mp h
  obtain ⟨g,hg,hb⟩ := kernel_zero_uniform_majorant kernel ha hr
  obtain ⟨F,hF,_,he⟩ := kernel_mellin_analytic kernel ha hr
  have hi (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) : IntegrableOn (fun u => kernelZeroTerm kernel a r u y ρ.val) (Ioc 0 (1/8)) := by
    let z := fun w : ℝ => ρ.val-(w:ℂ)
    have hz (w : ℝ) (hw : w ∈ Icc (0:ℝ) (1/8)) : 0 < (z w).re := by
      simp only [z,Complex.sub_re,Complex.ofReal_re,ρ.property.1]
      linarith [hw.2]
    let m : ℂ := (betaMultiplicity ρ.val : ℂ)
    have hc : ContinuousOn (fun w : ℝ => -m * (F (z w)*Complex.exp (z w*y))) (Icc 0 (1/8)) := by
      intro u hu
      have hf : ContinuousAt (fun w => F (z w)) u := (hF _ (hz u hu)).continuousAt.comp (f := z) (by dsimp [z]; fun_prop)
      exact (continuousAt_const.mul (hf.mul (show ContinuousAt (fun w => Complex.exp (z w*y)) u by dsimp [z]; fun_prop))).continuousWithinAt
    apply ContinuousOn.integrableOn_Icc (a := 0) (b := 1/8) _ |>.mono_set Ioc_subset_Icc_self
    apply hc.congr
    intro w hw
    change -m * (mellin _ (z w) * _) = -m * (F (z w) * _)
    rw [he _ (hz w hw)]
  have hb' (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (1/8)) :
      ‖kernelZeroTerm kernel a r u y ρ.val‖ ≤ |g ρ| * Real.exp (y/2) := by
    apply (hb ρ u y ⟨hu.1.le,hu.2⟩).trans
    apply mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hu.1.le hy])) (Real.exp_pos _).le (abs_nonneg _)
  apply (integral_tsum_of_summable_integral_norm hi _).symm
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (1/8))
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
    ((hg.abs.mul_right (Real.exp (y/2))).mul_left (μ.real univ))
  intro ρ
  have hc : IntegrableOn (fun _ : ℝ => |g ρ| * Real.exp (y/2)) (Ioc 0 (1/8)) :=
    integrableOn_const (by simp)
  apply (integral_mono_ae (hi ρ).norm hc ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (hb' ρ))).trans_eq
  simp [integral_const,μ,smul_eq_mul]

/-- Whole-line shift with an absolutely summable, unordered residue series. -/
theorem small_shift_integral_eq_tsum (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1/8) (hy : 0 ≤ y) :
    let f := shiftedKernelIntegrand kernel a r u y
    I*(∫ v : ℝ, f (2+v*I)) - I*(∫ v : ℝ, f (1/4+v*I)) =
      (2*(Real.pi:ℂ)*I)*∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
        kernelZeroTerm kernel a r u y ρ := by
  classical
  intro f
  let Z := {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}
  obtain ⟨H,S,hH,hS,hlim⟩ := small_shift_zero_sum_limit kernel hRH ha hr hu hu' hy
  let shift := fun ρ : Z => ρ.val-(u:ℂ)
  have hinj : Function.Injective shift := fun _ _ he => Subtype.ext (sub_left_injective he)
  let F := fun n => (S n).preimage shift hinj.injOn
  have hmem (n) (ρ : Z) : ρ ∈ F n ↔ |ρ.val.im| ≤ H n := by
    change _ ∈ Finset.preimage .. ↔ _
    rw [Finset.mem_preimage,hS]
    simp only [shift,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
      sub_add_cancel,ρ.property.1,ρ.property.2,and_true]
    exact ⟨fun h => h.2.2,fun h => ⟨by linarith,by linarith,h⟩⟩
  have htop : Filter.Tendsto F Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro s
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (fun _ => Finset.empty_subset _)
    | insert ρ s _ ih =>
      filter_upwards [ih,(Filter.tendsto_atTop.mp hH) |ρ.val.im|] with n hs hn
      exact Finset.insert_subset ((hmem n ρ).mpr hn) hs
  have hs := Summable.of_norm (kernel_zero_series_absolute kernel y ha hr (by linarith : u < 1/2))
  have hsum := hs.hasSum.comp htop
  have he (n : ℕ) : ∑ ρ ∈ F n, kernelZeroTerm kernel a r u y ρ.val =
      ∑ p ∈ S n, -(betaMultiplicity (p+u) : ℂ) *
          (mellin (fun t => (kernel.K a r t : ℂ)) p * Complex.exp (p*y)) := by
    apply Finset.sum_bij (fun ρ _ => shift ρ)
    · intro ρ h; exact Finset.mem_preimage.mp h
    · intro _ _ _ _ h; exact hinj h
    · intro p hp
      obtain ⟨hx,_,_,hz⟩ := (hS n p).mp hp
      have hx' : 0 < (p+(u:ℂ)).re := by simp only [add_re,ofReal_re]; linarith
      let ρ : Z := ⟨p+u,beta_positive_zero_re hRH hx' hz,hz⟩
      have e : shift ρ = p := add_sub_cancel_right .. 
      exact ⟨ρ,Finset.mem_preimage.mpr (e ▸ hp),e⟩
    · intro ρ _
      simp [kernelZeroTerm,shift]
  exact tendsto_nhds_unique hlim ((hsum.const_mul (2*(Real.pi:ℂ)*I)).congr
    (fun n => congrArg (fun s : ℂ => (2*(Real.pi:ℂ)*I)*s) (he n)))

end FujiiPaper
