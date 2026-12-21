import MiddleScaleRace

open Real Set MeasureTheory
namespace FujiiPaper
noncomputable section

/-- Density of the counting threshold X times an exponential variable to the power 1/a. -/
def thresholdDensity (a X t : ℝ) :=
  a/t * (((t/X)^a) * exp (-((t/X)^a)))

theorem threshold_integral_substitution {a X : ℝ} (ha : 0 < a) (hx : 0 < X) (f : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), f (X*u^a⁻¹)*exp (-u)) =
      ∫ t in Ioi (0:ℝ), f t * thresholdDensity a X t := by
  let g := fun t : ℝ => (t/X)^a
  have inv {t : ℝ} (ht : 0 < t) : X*(g t)^a⁻¹ = t := by
    dsimp [g]
    rw [← rpow_mul (div_pos ht hx).le,mul_inv_cancel₀ ha.ne',rpow_one]
    field_simp
  have image : g '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact rpow_pos_of_pos (div_pos ht hx) _
    · intro hu
      refine ⟨X*u^a⁻¹,mul_pos hx (rpow_pos_of_pos hu _),?_⟩
      dsimp only [g]
      rw [mul_div_cancel_left₀ _ hx.ne',← rpow_mul hu.le,inv_mul_cancel₀ ha.ne',rpow_one]
  have deriv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivWithinAt g (a/t*g t) (Ioi 0) t := by
    have h := ((hasDerivAt_id t).div_const X).rpow_const (p := a)
      (Or.inl (div_pos ht hx).ne')
    convert h.hasDerivWithinAt using 1
    dsimp [g]
    rw [rpow_sub (div_pos ht hx),rpow_one]
    field_simp
  have sub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi deriv
    (show InjOn g (Ioi 0) from fun t ht u hu e => (inv ht).symm.trans ((congrArg (fun v : ℝ =>
      X*v^a⁻¹) e).trans (inv hu))) (fun u => f (X*u^a⁻¹)*exp (-u))
  rw [image] at sub
  rw [sub]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_of_pos (mul_pos (div_pos ha ht) (rpow_pos_of_pos (div_pos ht hx) _)),smul_eq_mul,inv ht]
  dsimp [g,thresholdDensity]
  ring

theorem thresholdDensity_pos {a X t : ℝ} (ha : 0 < a) (hx : 0 < X) (ht : 0 < t) :
    0 < thresholdDensity a X t := mul_pos (div_pos ha ht)
      (mul_pos (rpow_pos_of_pos (div_pos ht hx) _) (exp_pos _))

theorem thresholdDensity_le {a X t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    thresholdDensity a X t ≤ a/(exp 1*t) := by
  let u := (t/X)^a
  have h : u ≤ exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
  rw [exp_sub] at h
  have h' : u * exp (-u) ≤ (exp 1)⁻¹ := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    simpa [div_eq_inv_mul] using h
  apply (mul_le_mul_of_nonneg_left h' (div_pos ha ht).le).trans_eq
  ring

theorem race_eq_threshold_integral (kernel : MellinFamily) {a X : ℝ} (ha : 0 < a) (hx : 0 < X) :
    race kernel a 1 X = ∫ t in Ioi (0:ℝ), (modFourLead ⌊t⌋₊ : ℝ)*thresholdDensity a X t := by
  rw [race_eq_count_integral kernel ha hx,← threshold_integral_substitution ha hx]
  simp only [modFourLead,Int.cast_sub,Int.cast_natCast]

/-- The error over exceptional integer cells is controlled by the total discrete
deficit and the smallest threshold in those cells. -/
theorem threshold_deficit_cells {a X L : ℝ} (ha : 0 < a) (hx : 0 < X) (hL : 0 < L)
    (S : Finset ℕ) (D : ℕ → ℝ) (hn : ∀ n ∈ S, L ≤ (n:ℝ)) (hd : ∀ n ∈ S, 0 ≤ D n) :
    (∫ u in Ioi (0:ℝ),
      (∑ n ∈ S, (Ico (n:ℝ) (n+1)).indicator (fun _ => D n) (X*u^a⁻¹))*exp (-u)) ≤
      (a/(exp 1*L)) * ∑ n ∈ S, D n := by
  rw [threshold_integral_substitution ha hx (fun t => ∑ n ∈ S,
    (Ico (n:ℝ) (n+1)).indicator (fun _ => D n) t)]
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := fun (n : ℕ) (t : ℝ) => (Ico (n:ℝ) (n+1)).indicator (fun _ => D n) t * thresholdDensity a X t
  let G := fun (n : ℕ) => (Ico (n:ℝ) (n+1)).indicator (fun _ => (a/(exp 1*L))*D n)
  have gi (n : ℕ) : Integrable (G n) μ := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)
  have gc (n : ℕ) (hn' : n ∈ S) : (∫ t, G n t ∂μ) = (a/(exp 1*L))*D n := by
    dsimp [G,μ]
    rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico (n:ℝ) (n+1) ⊆ Ioi 0 from fun _ ht => (hL.trans_le (hn n hn')).trans_le ht.1),
      setIntegral_const]
    simp [measureReal_def,Real.volume_Ico]
  have fb (n : ℕ) (ns : n ∈ S) (t : ℝ) : ‖F n t‖ ≤ G n t := by
    by_cases ht : t ∈ Ico (n:ℝ) (n+1)
    · have hLt : L ≤ t := (hn n ns).trans ht.1
      dsimp only [F,G]
      rw [indicator_of_mem ht, indicator_of_mem ht, Real.norm_of_nonneg
        (mul_nonneg (hd n ns) (thresholdDensity_pos ha hx (hL.trans_le hLt)).le),mul_comm (D n)]
      exact mul_le_mul_of_nonneg_right ((thresholdDensity_le ha (hL.trans_le hLt)).trans
        (div_le_div_of_nonneg_left ha.le (mul_pos (exp_pos _) hL)
          (mul_le_mul_of_nonneg_left hLt (exp_pos _).le))) (hd n ns)
    · simp [F,G,indicator_of_notMem ht]
  have fi (n : ℕ) (ns : n ∈ S) : Integrable (F n) μ := by
    apply (gi n).mono' _ (ae_of_all _ (fb n ns))
    dsimp [F,thresholdDensity]
    fun_prop (disch := exact measurableSet_Ico)
  simp only [Finset.sum_mul]
  change (∫ t, ∑ n ∈ S, F n t ∂μ) ≤ _
  rw [integral_finset_sum _ fi,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n ns
  rw [← gc n ns]
  exact integral_mono (fi n ns) (gi n) fun t => (le_abs_self _).trans (fb n ns t)

/-- In the middle-scale range this fixed interval of exponential parameters
always gives thresholds inside the tabulated window. -/
theorem parameter_inside_count_window {a X u : ℝ} (ha : 10 ≤ a) (lo : 600 ≤ X)
    (hi : X ≤ 1000000) (hu : u ∈ Ico (1/10:ℝ) 2) :
    X*u^a⁻¹ ∈ Ico (463:ℝ) 3000000 := by
  have ha0 : 0 < a := by linarith
  have hx : 0 < X := by linarith
  have hupos : 0 < u := (by norm_num : (0:ℝ) < 1/10).trans_le hu.1
  constructor
  · change 463 ≤ X*u^a⁻¹
    rw [mul_comm X]
    apply (div_le_iff₀ hx).mp
    rw [le_rpow_inv_iff_of_pos (by positivity) hupos.le ha0]
    have hb : 463/X ≤ 463/600 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) lo
    calc
      _ ≤ (463/600:ℝ)^a := rpow_le_rpow (by positivity) hb ha0.le
      _ ≤ (463/600:ℝ)^(10:ℝ) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha
      _ ≤ 1/10 := by norm_num
      _ ≤ _ := hu.1
  · have hr : u^a⁻¹ ≤ 2 := by
      have h := rpow_le_rpow hupos.le hu.2.le (inv_nonneg.mpr ha0.le)
      exact h.trans ((rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
        (inv_le_one_of_one_le₀ (by linarith : 1 ≤ a))).trans_eq (rpow_one _))
    apply lt_of_le_of_lt (mul_le_mul hi hr (rpow_nonneg hupos.le _) (by norm_num : (0:ℝ) ≤ 1000000))
    norm_num

theorem parameter_core_mass : (3:ℝ)/5 <
    ∫ u in Ico (1/10:ℝ) 2, exp (-u) := by
  let f := fun u : ℝ => exp (-u)
  have cut (z : ℝ) : (∫ u in Ici z, f u) = exp (-z) := by
    rw [integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have hi (z : ℝ) : IntegrableOn f (Ici z) := Integrable.of_integral_ne_zero ((cut z).trans_ne (exp_pos _).ne')
  have split := setIntegral_union (s := Ico (1/10:ℝ) 2) (t := Ici 2)
    (show Disjoint (Ico (1/10:ℝ) 2) (Ici 2) from disjoint_left.mpr fun _ h h' => h.2.not_ge h')
    measurableSet_Ici ((hi (1/10)).mono_set Ico_subset_Ici_self) (hi 2)
  have union : Ico (1/10:ℝ) 2 ∪ Ici 2 = Ici (1/10:ℝ) := by ext; simp; grind
  rw [union,cut,cut] at split
  have lower := Real.add_one_le_exp (-(1/10:ℝ))
  have upper : exp (-(2:ℝ)) ≤ 1/5 := by
    rw [exp_neg,← one_div]; apply one_div_le_one_div_of_le (by norm_num)
    have := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at this
    exact this
  dsimp only [f] at split
  linarith

theorem threshold_far_tail_bound {a X u : ℝ} (ha : 10 ≤ a) (hx : 0 < X)
    (hi : X ≤ 1000000) (hu : 0 < u) (ht : 3000000 ≤ X*u^a⁻¹) :
    (modFourLead ⌊X*u^a⁻¹⌋₊ : ℝ)*exp (-u) ≤
      (Ioi (100:ℝ)).indicator (fun v => 2000002*exp ((-1/2)*v)) u := by
  have ha' : 0 < a := by linarith
  have h3 : 3 ≤ u^a⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right hi (rpow_pos_of_pos hu a⁻¹).le
    linarith
  rw [le_rpow_inv_iff_of_pos (by norm_num) hu.le ha'] at h3
  have h100 : 100 < u := by
    have hh := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) ha
    norm_num at hh
    linarith
  rw [indicator_of_mem (show u ∈ Ioi (100:ℝ) from h100)]
  let t := X*u^a⁻¹
  have hp : u^a⁻¹ ≤ u := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u)
      (inv_le_one_of_one_le₀ (by linarith : 1 ≤ a))
  have ht0 : 0 ≤ t := (mul_pos hx (rpow_pos_of_pos hu _)).le
  have hc : (modFourCount 1 ⌊t⌋₊ : ℝ) ≤ ⌊t⌋₊ + (1:ℝ) := by
    exact_mod_cast Nat.count_le (p := fun n => n.Prime ∧ n % 4 = 1) (n := ⌊t⌋₊+1)
  have hlead : (modFourLead ⌊t⌋₊ : ℝ) ≤ 2000002*exp (u/2) := by
    simp only [modFourLead,Int.cast_sub,Int.cast_natCast]
    linarith [Nat.floor_le ht0, Nat.cast_nonneg (α := ℝ) (modFourCount 3 ⌊t⌋₊),
      show t ≤ 1000000*u from mul_le_mul hi hp (rpow_pos_of_pos hu _).le (by norm_num),
      add_one_le_exp (u/2),exp_pos (u/2)]
  apply (mul_le_mul_of_nonneg_right hlead (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add]; congr 2; ring

theorem far_tail_integral_lt :
    (∫ u in Ioi (100:ℝ), 2000002*exp ((-1/2)*u)) < 1/100 := by
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0)]
  norm_num
  have h : (2:ℝ)^50 ≤ exp 50 := by
    have e := Real.add_one_le_exp (1:ℝ)
    simpa [← exp_nat_mul] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ exp 1) 50)
  rw [show (-50:ℝ) = -(50:ℝ) by ring,exp_neg]
  field_simp
  linarith

end
end FujiiPaper
