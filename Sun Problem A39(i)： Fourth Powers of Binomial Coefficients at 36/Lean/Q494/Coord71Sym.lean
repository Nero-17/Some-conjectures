import Q494.ModularPrincipalGroup

namespace Q494.Modular
open Filter Topology UpperHalfPlane Q494.Eta

private theorem sym71_coset (F : ℂ → ℂ)
    (hlevel : ∀ M : IntMat, InW10 1 M → ∀ z : ℂ, 0 < z.im → F (fracAct M z) = F z)
    {g : ℤ} (hg : g ∣ 10) (hp : 0 < g) {A B : IntMat} (ha : InW10 g A) (hb : InW10 g B)
    (z : ℂ) (hz : 0 < z.im) : F (fracAct A z) = F (fracAct B z) := by
  obtain ⟨U,hu,hc,rfl⟩ := inW10_left_quotient hg hp.ne' ha hb
  have hd := positive_action B z (by rw [hb.1]; exact hp) hz
  rw [fracAct_mul U B z hd.1]
  exact hlevel U ⟨hu,one_dvd _,one_dvd _,hc⟩ _ hd.2

private theorem sym71_const (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hlevel : ∀ M : IntMat, InW10 1 M → ∀ z : ℂ, 0 < z.im → F (fracAct M z) = F z)
    (h2 : ∀ z : ℂ, 0 < z.im → F (fracAct sunTwo z) = F z)
    (h10 : ∀ z : ℂ, 0 < z.im → F (fracAct sunTen z) = F z)
    (a : ℂ) (ha : Tendsto (fun z : ℍ => F z) atImInfty (𝓝 a)) :
    ∀ z : ℂ, 0 < z.im → F z = a := by
  have hm : (fun z : ℍ => F z) ∈ modularPlus principalGroup := by
    apply principal_group_mem F
    · intro z
      exact (hF z z.im_pos).mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
    intro d χ hl W hw z hz
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hlevel W hw z hz
    · exact (sym71_coset F hlevel (by decide) (by decide) hw
        (show InW10 2 sunTwo by norm_num [InW10,sunTwo,Matrix.det_fin_two]) z hz).trans (h2 z hz)
    · exact (sym71_coset F hlevel (by decide) (by decide) hw
        (show InW10 10 sunTen by norm_num [InW10,sunTen,Matrix.det_fin_two]) z hz).trans (h10 z hz)
    · refine (sym71_coset F hlevel (by decide) (by decide) hw
        (show InW10 5 sunFive by norm_num [InW10,sunFive,Matrix.det_fin_two]) z hz).trans ?_
      have hd := positive_action sunTen z (by norm_num [sunTen,Matrix.det_fin_two]) hz
      have hrow (i : Fin 2) : rowValue (sunTwo * sunTen) i z = 2 * rowValue sunFive i z := by
        fin_cases i <;> norm_num [sunTwo,sunTen,sunFive,rowValue,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
      have e : fracAct (sunTwo * sunTen) z = fracAct sunFive z := by
        unfold fracAct
        rw [hrow,hrow,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
      rw [← e,fracAct_mul sunTwo sunTen z hd.1,h2 _ hd.2,h10 _ hz]
  have hb : Asymptotics.IsBigO atImInfty (fun w : ℍ => F w) (fun _ => (1 : ℂ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖a‖ + 1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp ha 1 zero_lt_one] with w hw
    rw [norm_one,mul_one]
    have he := dist_triangle (F w) a 0
    rw [dist_zero_right,dist_zero_right] at he
    change dist (F w) a < 1 at hw
    linarith
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  have ht : Tendsto (fun v : ℍ => F v) atImInfty (𝓝 (F w)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℍ => F w) atImInfty (𝓝 (F w))).congr'
      (Filter.Eventually.of_forall (principal_group_constant _ hm hb w))
  exact tendsto_nhds_unique ht ha

private theorem sym71_conj {g : ℤ} {M : IntMat} (hm : InW10 g M) :
    ∃ N : IntMat, InW10 g N ∧ sunTen * M = N * sunTen := by
  obtain ⟨hd,ha,hb,c,hc⟩ := hm
  refine ⟨!![M 1 1,-c; -10 * M 0 1,M 0 0], ⟨?_,hb,ha,?_⟩,?_⟩
  · rw [Matrix.det_fin_two,hc] at hd
    norm_num [Matrix.det_fin_two]
    linear_combination hd
  · exact ⟨-M 0 1,by simp⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sunTen,Matrix.mul_apply,Fin.sum_univ_two,hc] <;> ring

set_option maxHeartbeats 1200000 in
theorem coord71_sym_constant (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hlevel : ∀ M : IntMat, InW10 1 M → ∀ z : ℂ, 0 < z.im → F (fracAct M z) = F z)
    (h2 : ∀ z : ℂ, 0 < z.im → F (fracAct sunTwo z) = F z)
    (a b : ℂ) (ha : Tendsto (fun z : ℍ => F z) atImInfty (𝓝 a))
    (hb : Tendsto (fun z : ℍ => F (fracAct sunTen z)) atImInfty (𝓝 b)) :
    ∀ z : ℂ, 0 < z.im → F z = a := by
  let G := F ∘ fracAct sunTen
  have ht := fun (z : ℂ) (hz : 0 < z.im) =>
    positive_action sunTen z (by norm_num [sunTen,Matrix.det_fin_two]) hz
  have hG (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ G z :=
    (hF _ (ht z hz).2).comp z (act_derivative sunTen z (ht z hz).1).differentiableAt
  have hswap (z : ℂ) (hz : 0 < z.im) : G (fracAct sunTen z) = F z := by
    change F (fracAct sunTen (fracAct sunTen z)) = F z
    rw [← fracAct_mul sunTen sunTen z (ht z hz).1]
    congr 1
    norm_num [fracAct,rowValue,sunTen,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hGl (M : IntMat) (hm : InW10 1 M) (z : ℂ) (hz : 0 < z.im) :
      G (fracAct M z) = G z := by
    obtain ⟨N,hn,he⟩ := sym71_conj hm
    have hd := positive_action M z (by rw [hm.1]; decide) hz
    change F (fracAct sunTen (fracAct M z)) = F (fracAct sunTen z)
    rw [← fracAct_mul sunTen M z hd.1,he,fracAct_mul N sunTen z (ht z hz).1,hlevel N hn _ (ht z hz).2]
  have hG2 (z : ℂ) (hz : 0 < z.im) : G (fracAct sunTwo z) = G z := by
    have hm : InW10 2 sunTwo := by norm_num [InW10,sunTwo,Matrix.det_fin_two]
    obtain ⟨N,hn,he⟩ := sym71_conj hm
    have hd := positive_action sunTwo z (by rw [hm.1]; decide) hz
    change F (fracAct sunTen (fracAct sunTwo z)) = F (fracAct sunTen z)
    rw [← fracAct_mul sunTen sunTwo z hd.1,he,fracAct_mul N sunTen z (ht z hz).1,
      sym71_coset F hlevel (by decide) (by decide) hn hm _ (ht z hz).2,h2 _ (ht z hz).2]
  have hsum := sym71_const (fun z => F z + G z)
    (fun z hz => (hF z hz).add (hG z hz))
    (fun M hm z hz => by dsimp only; rw [hlevel M hm z hz,hGl M hm z hz])
    (fun z hz => by dsimp only; rw [h2 z hz,hG2 z hz])
    (fun z hz => by dsimp only; rw [hswap z hz]; exact add_comm _ _) (a+b) (ha.add hb)
  have hdiff := sym71_const (fun z => (F z - G z)^2)
    (fun z hz => ((hF z hz).sub (hG z hz)).pow 2)
    (fun M hm z hz => by dsimp only; rw [hlevel M hm z hz,hGl M hm z hz])
    (fun z hz => by dsimp only; rw [h2 z hz,hG2 z hz])
    (fun z hz => by dsimp only; rw [hswap z hz]; change (G z - F z)^2 = (F z - G z)^2; ring) ((a-b)^2) ((ha.sub hb).pow 2)
  let w : ℂ := Complex.I * Real.sqrt 10 / 10
  have hw : 0 < w.im := by norm_num [w,Complex.div_im] <;> positivity
  have he : fracAct sunTen w = w := by
    apply (div_eq_iff (ht w hw).1).mpr
    have hs : w ^ 2 = -1 / 10 := by
      rw [show w = Complex.I * Real.sqrt 10 / 10 by rfl,div_pow,mul_pow,Complex.I_sq,
        ← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    norm_num [sunTen,rowValue]
    linear_combination -10 * hs
  have hzero : (a-b)^2 = 0 := by
    rw [← hdiff w hw]
    dsimp only
    rw [show G w = F w from congrArg F he,sub_self,zero_pow (by decide : 2 ≠ 0)]
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  intro z hz
  have hfg : F z = G z := sub_eq_zero.mp (sq_eq_zero_iff.mp ((hdiff z hz).trans hzero))
  have hs : F z + G z = a+b := hsum z hz
  linear_combination (hs + hfg - hab) / 2

end Q494.Modular
