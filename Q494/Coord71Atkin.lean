import Q494.Coord71Join
import Q494.EtaCusps

namespace Q494.Modular
open Q494.Eta

theorem coord71_weights :
    ∀ r ∈ ({hRow, uRow} : Set Row),
      r.a + 2*r.b + 5*r.c + 10*r.d = -24 ∧
      10*r.a + 5*r.b + 2*r.c + r.d = 24 := by
  intro r hr
  rcases (show r = hRow ∨ r = uRow from hr) with rfl | rfl <;> decide

theorem coord71_cusp_matrices :
    (sunTen 0 0, sunTen 1 0) = (0,10) ∧
    ((sunTen * sunTwo) 0 0, (sunTen * sunTwo) 1 0) = (-10,20) ∧
    cuspEquivalent (-1) 2 1 2 ∧
    (sunTwo 0 0, sunTwo 1 0) = (2,10) := by
  refine ⟨by decide, ?_, ⟨1,1,0,1,by decide⟩, by decide⟩
  norm_num [sunTen,sunTwo,Matrix.mul_apply,Fin.sum_univ_two]

theorem coord71_h_coset {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {g : ℤ} (hg : g ∣ 10) (hp : 0 < g) {A B : IntMat} (ha : InW10 g A) (hb : InW10 g B)
    (z : ℂ) (hz : 0 < z.im) : coord71H (fracAct A z) = coord71H (fracAct B z) := by
  obtain ⟨U,hu,hc,rfl⟩ := inW10_left_quotient hg hp.ne' ha hb
  have hd := positive_action B z (by rw [hb.1]; exact hp) hz
  rw [fracAct_mul U B z hd.1]
  exact h.newman hRow h_newman (U 0 0) (U 0 1) (U 1 0) (U 1 1)
    (by simpa [Matrix.det_fin_two] using hu) hc _ hd.2

theorem coord71_atkin {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {A B : IntMat} (ha : InW10 2 A) (hb : InW10 10 B) (z : ℂ) (hz : 0 < z.im) :
    coord71H (fracAct A z) = wTwo (coord71H z) ∧
    coord71H (fracAct B z) = 20 / coord71H z := by
  rw [coord71_h_coset h (by decide) (by decide) ha
        (show InW10 2 sunTwo by norm_num [InW10,sunTwo,Matrix.det_fin_two]) z hz,
      coord71_h_coset h (by decide) (by decide) hb
        (show InW10 10 sunTen by norm_num [InW10,sunTen,Matrix.det_fin_two]) z hz]
  exact (coord71_actual h z hz).2.2

end Q494.Modular
