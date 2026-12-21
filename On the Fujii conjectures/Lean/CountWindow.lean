import CountDensity

open Real Set MeasureTheory
namespace FujiiPaper
noncomputable section

def firstExceptionCells := Finset.Ico 26833 26927
def secondExceptionCells := Finset.Ico 616769 633883
def countDeficit (n : ℕ) := (1 + modFourLead n).toNat

/-- Three finite arithmetic checks suffice for the large middle-scale window. -/
structure CountWindowBounds : Prop where
  outside : ∀ n : ℕ, 463 ≤ n → n < 3000000 → n ∉ firstExceptionCells →
    n ∉ secondExceptionCells → modFourLead n ≤ -1
  first : ∑ n ∈ firstExceptionCells, countDeficit n ≤ 64
  second : ∑ n ∈ secondExceptionCells, countDeficit n ≤ 12000

private def loss (S : Finset ℕ) (t : ℝ) :=
  ∑ n ∈ S, (Ico (n:ℝ) (n+1)).indicator (fun _ => (countDeficit n : ℝ)) t

private theorem loss_value (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    loss S t = if ⌊t⌋₊ ∈ S then (countDeficit ⌊t⌋₊ : ℝ) else 0 := by
  have test (n : ℕ) : t ∈ Ico (n:ℝ) (n+1) ↔ ⌊t⌋₊ = n := by
    rw [Nat.floor_eq_iff ht]
    rfl
  classical
  simp [loss,Set.indicator,test,Finset.sum_ite_eq]

private theorem loss_integrable (S : Finset ℕ) {a X : ℝ} :
    IntegrableOn (fun u : ℝ => loss S (X*u^a⁻¹)*exp (-u)) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (∑ n ∈ S, (countDeficit n : ℝ))).mono'
  · dsimp [loss]
    fun_prop (disch := exact measurableSet_Ico)
  · apply ae_of_all
    intro u
    have nn (n : ℕ) : 0 ≤ (Ico (n:ℝ) (n+1)).indicator (fun _ => (countDeficit n : ℝ)) (X*u^a⁻¹) :=
      indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _
    have nloss : 0 ≤ loss S (X*u^a⁻¹) := Finset.sum_nonneg (fun n _ => nn n)
    rw [Real.norm_of_nonneg (mul_nonneg nloss (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply Finset.sum_le_sum
    intro n _
    by_cases h : X*u^a⁻¹ ∈ Ico (n:ℝ) (n+1)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; positivity

theorem first_order_negative_to_million_of_counts (kernel : MellinFamily) (tab : CountWindowBounds)
    {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hx : 0 < X) (hi : X ≤ 1000000) :
    race kernel a 1 X < 0 := by
  by_cases small : X ≤ 600
  · exact first_order_negative_to_600 kernel ha ha' hx small
  have lo : 600 ≤ X := le_of_not_ge small
  have ha0 : 0 < a := by linarith
  let μ := volume.restrict (Ioi (0:ℝ))
  let t := fun u : ℝ => X*u^a⁻¹
  let F := fun u => (modFourLead ⌊t u⌋₊ : ℝ)*exp (-u)
  let A := fun u => loss firstExceptionCells (t u)*exp (-u)
  let B := fun u => loss secondExceptionCells (t u)*exp (-u)
  let T := (Ioi (100:ℝ)).indicator (fun u => 2000002*exp ((-1/2)*u))
  let G := (Ico (1/10:ℝ) 2).indicator (fun u => exp (-u))
  have fi : Integrable F μ := by
    apply ((modFourCount_weight_integrable ha0 hx 1 5 (by decide)).sub
      (modFourCount_weight_integrable ha0 hx 3 3 (by decide))).congr
    exact ae_of_all _ fun u => by simp [F,t,modFourLead,sub_mul]
  have ai : Integrable A μ := loss_integrable _
  have bi : Integrable B μ := loss_integrable _
  have ti : Integrable T μ := ((integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 100).const_mul 2000002)).integrableOn
  have gi : Integrable G μ := ((integrable_indicator_iff measurableSet_Ico).mpr
    ((integrableOn_exp_neg_Ioi 0).mono_set (show Ico (1/10:ℝ) 2 ⊆ Ioi 0 from fun _ h =>
      (by norm_num : (0:ℝ)<1/10).trans_le h.1))).integrableOn
  have point (u : ℝ) (hu : 0 < u) : F u ≤ A u + B u + T u - G u := by
    have pt : 0 ≤ t u := (mul_pos hx (rpow_pos_of_pos hu _)).le
    have av := loss_value firstExceptionCells pt
    have bv := loss_value secondExceptionCells pt
    have an : 0 ≤ A u := by dsimp [A]; rw [av]; positivity
    have bn : 0 ≤ B u := by dsimp [B]; rw [bv]; positivity
    have tn : 0 ≤ T u := indicator_nonneg (fun _ _ => by positivity) _
    by_cases high : 3000000 ≤ t u
    · have g0 : u ∉ Ico (1/10:ℝ) 2 := fun h => (parameter_inside_count_window ha lo hi h).2.not_ge high
      have hh := threshold_far_tail_bound ha hx hi hu high
      change F u ≤ T u at hh
      dsimp only [G]; rw [indicator_of_notMem g0]; linarith
    by_cases low : t u < 463
    · have g0 : u ∉ Ico (1/10:ℝ) 2 := fun h => low.not_ge (parameter_inside_count_window ha lo hi h).1
      have hh := modFourLead_nonpositive_to_1200 (n := ⌊t u⌋₊) (by
        have h : (⌊t u⌋₊ : ℝ) ≤ 1200 := (Nat.floor_le pt).trans (by linarith)
        exact_mod_cast h)
      have hf : F u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) (exp_pos _).le
      dsimp only [G]; rw [indicator_of_notMem g0]; linarith
    have low' : 463 ≤ ⌊t u⌋₊ := (Nat.le_floor_iff pt).mpr (by push_cast; linarith)
    have high' : ⌊t u⌋₊ < 3000000 := by
      by_contra! h
      exact high ((Nat.le_floor_iff pt).mp h)
    have hs : (modFourLead ⌊t u⌋₊ : ℝ)+1 ≤ loss firstExceptionCells (t u) + loss secondExceptionCells (t u) := by
      rw [av,bv]
      have d : modFourLead ⌊t u⌋₊ + 1 ≤ (countDeficit ⌊t u⌋₊ : ℤ) := by
        dsimp [countDeficit]; omega
      have dd : (modFourLead ⌊t u⌋₊ : ℝ)+1 ≤ countDeficit ⌊t u⌋₊ := by exact_mod_cast d
      split_ifs with h1 h2 h2 <;> first | linarith [Nat.cast_nonneg (α := ℝ) (countDeficit ⌊t u⌋₊)] |
        exact_mod_cast (show modFourLead ⌊t u⌋₊+1 ≤ (0:ℤ)+0 by linarith [tab.outside _ low' high' h1 h2])
    have H : F u + exp (-u) ≤ A u+B u := by
      simpa only [add_mul,one_mul,F,A,B] using mul_le_mul_of_nonneg_right hs (exp_pos (-u)).le
    have gg : G u ≤ exp (-u) := by
      dsimp only [G]
      by_cases h : u ∈ Ico (1/10:ℝ) 2
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]; exact (exp_pos _).le
    linarith
  have eqv : race kernel a 1 X = ∫ u, F u ∂μ := by
    simpa only [F,t,modFourLead,Int.cast_sub,Int.cast_natCast,μ] using race_eq_count_integral kernel ha0 hx
  rw [eqv]
  apply (integral_mono_ae fi (((ai.add bi).add ti).sub gi)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono point)).trans_lt
  change (∫ u, (A u+B u+T u)-G u ∂μ) < 0
  have iab : Integrable (fun u => A u+B u) μ := ai.add bi
  have iabt : Integrable (fun u => A u+B u+T u) μ := iab.add ti
  rw [integral_sub iabt gi,integral_add iab ti,integral_add ai bi]
  have tg : (∫ u, T u ∂μ) < 1/100 := by
    dsimp [T,μ]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (show Ioi (100:ℝ) ⊆ Ioi 0 from fun _ h => (by norm_num : (0:ℝ)<100).trans h)]
    exact far_tail_integral_lt
  have gg : 3/5 < ∫ u, G u ∂μ := by
    dsimp [G,μ]
    rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico (1/10:ℝ) 2 ⊆ Ioi 0 from fun _ h => (by norm_num : (0:ℝ)<1/10).trans_le h.1)]
    exact parameter_core_mass
  have estimate (S : Finset ℕ) (L N : ℕ) (hL : 0 < L) (hn : ∀ n ∈ S, L ≤ n)
      (hN : ∑ n ∈ S, countDeficit n ≤ N) :
      (∫ u, loss S (t u)*exp (-u) ∂μ) ≤ 45/(2*L)*N := by
    apply (threshold_deficit_cells ha0 hx (by exact_mod_cast hL : (0:ℝ)<L) S _
      (fun n ns => by exact_mod_cast hn n ns) (fun n _ => Nat.cast_nonneg (countDeficit n))).trans
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    apply mul_le_mul _ (by exact_mod_cast hN) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
    exact div_le_div₀ (by norm_num) ha' (by positivity) (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg L))
  have hA := estimate firstExceptionCells 26833 64 (by decide) (fun _ h => (Finset.mem_Ico.mp h).1) tab.first
  have hB := estimate secondExceptionCells 616769 12000 (by decide) (fun _ h => (Finset.mem_Ico.mp h).1) tab.second
  change (∫ u, A u ∂μ) ≤ _ at hA
  change (∫ u, B u ∂μ) ≤ _ at hB
  norm_num at hA hB
  linarith

end
end FujiiPaper
