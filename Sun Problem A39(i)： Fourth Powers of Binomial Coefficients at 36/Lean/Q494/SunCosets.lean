import Q494.SunEta

namespace Q494.Modular
open Q494.Eta

def sunTwo : IntMat := !![2,-1;10,-4]
def sunTen : IntMat := !![0,-1;10,0]
def sunFive : IntMat := !![-5,-1;-20,-5]

theorem sunU_coset {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {g : ℤ} (hg : g ∣ 10) (hp : 0 < g) {A B : IntMat} (ha : InW10 g A) (hb : InW10 g B)
    (z : ℂ) (hz : 0 < z.im) : sunU (fracAct A z) = sunU (fracAct B z) := by
  obtain ⟨U,hu,hc,rfl⟩ := inW10_left_quotient hg hp.ne' ha hb
  have hd := positive_action B z (by rw [hb.1]; exact hp) hz
  rw [fracAct_mul U B z hd.1]
  exact sunU_level h U ⟨hu,one_dvd _,one_dvd _,hc⟩ _ hd.2

theorem sunU_five (h2 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTwo z) = sunU z)
    (h10 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTen z) = 25 / sunU z)
    (z : ℂ) (hz : 0 < z.im) : sunU (fracAct sunFive z) = 25 / sunU z := by
  have hd := positive_action sunTen z (by norm_num [sunTen,Matrix.det_fin_two]) hz
  have hrow (i : Fin 2) : rowValue (sunTwo * sunTen) i z = 2 * rowValue sunFive i z := by
    fin_cases i <;> norm_num [sunTwo,sunTen,sunFive,rowValue,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have e : fracAct (sunTwo * sunTen) z = fracAct sunFive z := by
    unfold fracAct
    rw [hrow,hrow,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  rw [← e,fracAct_mul sunTwo sunTen z hd.1,h2 _ hd.2,h10 _ hz]

theorem sunU_labels {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (h2 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTwo z) = sunU z)
    (h10 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTen z) = 25 / sunU z)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W) :
    0 < W.det ∧ ((χ = 1 ∧ ∀ z : ℂ, 0 < z.im → sunU (fracAct W z) = sunU z) ∨
      (χ = -1 ∧ ∀ z : ℂ, 0 < z.im → sunU (fracAct W z) = 25 / sunU z)) := by
  rw [hw.1]
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by decide,.inl ⟨rfl,sunU_level h W hw⟩⟩
  · refine ⟨by decide,.inl ⟨rfl,fun z hz => ?_⟩⟩
    exact (sunU_coset h (by decide) (by decide) hw
      (show InW10 2 sunTwo by norm_num [InW10,sunTwo,Matrix.det_fin_two]) z hz).trans (h2 z hz)
  · refine ⟨by decide,.inr ⟨rfl,fun z hz => ?_⟩⟩
    exact (sunU_coset h (by decide) (by decide) hw
      (show InW10 10 sunTen by norm_num [InW10,sunTen,Matrix.det_fin_two]) z hz).trans (h10 z hz)
  · refine ⟨by decide,.inr ⟨rfl,fun z hz => ?_⟩⟩
    exact (sunU_coset h (by decide) (by decide) hw
      (show InW10 5 sunFive by norm_num [InW10,sunFive,Matrix.det_fin_two]) z hz).trans
        (sunU_five h2 h10 z hz)

theorem sun_cm_sign {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (h2 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTwo z) = sunU z)
    (h10 : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTen z) = 25 / sunU z)
    {p : ℕ} (hp : 0 < p) : cmSignLaw p (sunH sunU) := by
  intro g χ hl W hw i
  have hd : 0 < (hecke p i).det := by cases i <;> simp [hecke,Matrix.det_fin_two,hp]
  have hz := (positive_action (hecke p i) (cmRadical/10) hd cmTau_im_pos).2
  obtain ⟨hdw,he⟩ := sunU_labels h h2 h10 hl hw
  exact (sunU_action W _ hdw hz χ he).2.2

end Q494.Modular

