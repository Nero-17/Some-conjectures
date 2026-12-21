import SquareDerivative

open Complex Filter MeasureTheory Set
namespace FujiiPaper

/-- Removing the central finite sum from the odd-prime sum costs at most
the two absolute tails, provided the lower cutoff already includes two. -/
private theorem odd_prime_tail_comparison (f : ℕ → ℝ) {l h : ℝ} (hl : 2 ≤ l) (hlh : l ≤ h)
    (hL : Summable (fun p : Nat.Primes => if (p.val:ℝ) ≤ l then |f p.val| else 0))
    (hH : Summable (fun p : Nat.Primes => if h < (p.val:ℝ) then |f p.val| else 0)) :
    let S := (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).filter Nat.Prime
    let F := fun p : Nat.Primes => if p.val = 2 then 0 else f p.val
    Summable F ∧ |(∑' p, F p) - ∑ n ∈ S, f n| ≤
      (∑' p : Nat.Primes, if (p.val:ℝ) ≤ l then |f p.val| else 0) +
      (∑' p : Nat.Primes, if h < (p.val:ℝ) then |f p.val| else 0) := by
  classical
  intro S F
  let W := (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).subtype Nat.Prime
  let mid := fun p : Nat.Primes => if p ∈ W then f p.val else 0
  have hm : HasSum mid (∑ n ∈ S, f n) := by
    have hsum : HasSum mid (∑ p ∈ W, mid p) := hasSum_sum_of_ne_finset_zero
      (fun p hp => if_neg hp)
    convert hsum using 1
    calc
      _ = ∑ p ∈ W, f p.val := (Finset.sum_subtype_eq_sum_filter ..).symm
      _ = _ := Finset.sum_congr rfl fun p hp => (if_pos hp).symm
  have hmem (p : Nat.Primes) : p ∈ W ↔ l < (p.val:ℝ) ∧ (p.val:ℝ) ≤ h := by
    apply (Finset.mem_subtype (p := Nat.Prime) (a := p) (s := Finset.Ioc ⌊l⌋₊ ⌊h⌋₊)).trans
    rw [Finset.mem_Ioc,Nat.floor_lt (by linarith : 0 ≤ l),Nat.le_floor_iff (by linarith : 0 ≤ h)]
  let rem := fun p => F p - mid p
  have hb (p : Nat.Primes) : ‖rem p‖ ≤
      (if (p.val:ℝ) ≤ l then |f p.val| else 0) + (if h < (p.val:ℝ) then |f p.val| else 0) := by
    dsimp [rem,F,mid]

    by_cases hp : (p.val:ℝ) ≤ l
    · have hw := mt (fun h => ((hmem p).mp h).1) (not_lt.mpr hp)
      simp [hp,hw,not_lt.mpr (hp.trans hlh)]
      split <;> simp
    · have hlt := lt_of_not_ge hp
      have hne : p.val ≠ 2 := by intro he; rw [he] at hlt; norm_num at hlt; linarith
      by_cases hq : h < (p.val:ℝ)
      · have hw := mt (fun h => ((hmem p).mp h).2) (not_le.mpr hq)
        simp [hp,hq,hw,hne]
      · simp [hp,hq,(hmem p).mpr ⟨hlt,le_of_not_gt hq⟩,hne]
  have hr := (hL.add hH).of_norm_bounded hb
  have hF : HasSum F ((∑' p, rem p) + ∑ n ∈ S, f n) :=
    (hr.hasSum.add hm).congr_fun (fun p => by dsimp [rem]; ring)
  refine ⟨hF.summable,?_⟩
  rw [hF.tsum_eq,add_sub_cancel_right,← Real.norm_eq_abs,← hL.tsum_add hH]
  exact (norm_tsum_le_tsum_norm hr.norm).trans (hr.norm.tsum_le_tsum hb (hL.add hH))

private theorem exponential_tail_absorb {y b : ℝ} (hy : 0 < y) (hb : b ≤ 2/5) :
    Real.exp (b*y) ≤ 30^3 * Real.exp (y/2) / y^3 := by
  apply (le_div_iff₀ (pow_pos hy 3)).mpr
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ y/30)
    (show y/30 ≤ Real.exp (y/30) by linarith [Real.add_one_le_exp (y/30)]) 3
  rw [← Real.exp_nat_mul] at h
  have hp : y^3 ≤ 30^3 * Real.exp (3*(y/30)) := by nlinarith only [h]
  calc
    _ ≤ Real.exp (2/5*y)*(30^3 * Real.exp (3*(y/30))) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hy.le)) hp (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

/-- Full odd-prime square correction with the von Mangoldt coefficient 1/2. -/
theorem odd_prime_square_two_terms_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ Y,
      let M := mellin (fun t => (kernel.K a r t:ℂ))
      ‖(∑' p : Nat.Primes, if p.val = 2 then 0 else (kernel.K a r ((p.val:ℝ)^2*Real.exp (-y)):ℂ)/2) -
        (Real.exp (y/2)/(2*y):ℝ) • (M (1/2)-deriv M (1/2)/y)‖ ≤
          C*Real.exp (y/2)/y^3 := by
  obtain ⟨A,Y,hA,hY,hmid⟩ := prime_square_central_two_terms_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨L,hL,hlow⟩ := prime_square_lower_tail_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨H,hH,hhigh⟩ := prime_square_upper_tail_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨(A+(L+H)*30^3)/2, max Y (4*Real.log 2), by positivity, hY.trans (le_max_left ..),?_⟩
  intro a hₐ r hᵣ y hy M
  have hyY := (le_max_left _ _).trans hy
  have hp : 0 < y := by linarith
  let l := Real.exp (y/4)
  let h := Real.exp (3*y/4)
  let f := fun n : ℕ => kernel.K a r ((n:ℝ)^2 * Real.exp (-y))
  let F := fun p : Nat.Primes => if p.val = 2 then 0 else f p.val
  let S := ∑ n ∈ (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).filter Nat.Prime, f n
  let Z := (Real.exp (y/2)/y:ℝ) • (M (1/2)-deriv M (1/2)/y)
  have hl : 2 ≤ l := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith [(le_max_right _ _).trans hy])
  have h₁ := hlow a hₐ r hᵣ y hp.le
  have h₂ := hhigh a hₐ r hᵣ y
  obtain ⟨hs,he⟩ := odd_prime_tail_comparison f hl (Real.exp_le_exp.mpr (by linarith) : l ≤ h) h₁.1 h₂.1
  have hdiff : ‖((∑' p, F p : ℝ):ℂ)-(S:ℂ)‖ ≤ (L+H)*30^3*Real.exp (y/2)/y^3 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (he.trans (add_le_add h₁.2 h₂.2)).trans
    have hlo := exponential_tail_absorb hp (by norm_num : (3/8:ℝ) ≤ 2/5)
    have hhi := exponential_tail_absorb hp (by norm_num : (-1/2:ℝ) ≤ 2/5)
    rw [show 3*y/8 = (3/8)*y by ring, show -y/2 = (-1/2)*y by ring]
    calc
      _ ≤ L*(30^3*Real.exp (y/2)/y^3)+H*(30^3*Real.exp (y/2)/y^3) := by gcongr
      _ = _ := by ring
  have hm : ‖(S:ℂ)-Z‖ ≤ A*Real.exp (y/2)/y^3 := hmid a hₐ r hᵣ y hyY
  have htri := dist_triangle ((∑' p, F p : ℝ):ℂ) (S:ℂ) Z
  simp only [dist_eq_norm] at htri
  have hsum : (∑' p : Nat.Primes, if p.val = 2 then 0 else (f p.val:ℂ)/2) =
      ((∑' p, F p : ℝ):ℂ)/2 := by
    rw [Complex.ofReal_tsum, ← tsum_div_const]
    apply tsum_congr
    intro p
    by_cases he : p.val = 2 <;> simp [F,he]
  change ‖(∑' p : Nat.Primes, if p.val = 2 then 0 else (f p.val:ℂ)/2)-_‖ ≤ _
  rw [hsum,show (Real.exp (y/2)/(2*y):ℝ) • (M (1/2)-deriv M (1/2)/y) = Z/2 by
    dsimp [Z]; simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring,
    ← sub_div,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (htri.trans (add_le_add hdiff hm)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem race_exp_eq_character (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (race kernel a r (Real.exp y):ℂ) = ∑' p : Nat.Primes,
      (ZMod.χ₄ (p.val:ZMod 4):ℂ) * (kernel.K a r ((p.val:ℝ)*Real.exp (-y)):ℂ) := by
  let w := fun n : ℕ => (kernel.K a r ((n:ℝ)*Real.exp (-y)):ℂ)
  obtain ⟨C,hC,h⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := r) hr (by norm_num : 0 < (2:ℝ))
  have hs : Summable w := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left (C*Real.exp (2*y)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ n y (by exact_mod_cast hn)
  let A := fun k : ℕ => {n : ℕ | n.Prime ∧ n%4=k}
  unfold race
  simp only [Complex.ofReal_sub,Complex.ofReal_tsum,div_eq_mul_inv,← Real.exp_neg]
  change (∑' p : A 1, w p.val)-(∑' p : A 3, w p.val) = _
  rw [tsum_subtype (A 1) w,tsum_subtype (A 3) w,← (hs.indicator (A 1)).tsum_sub (hs.indicator (A 3))]
  let g := fun n : ℕ => (ZMod.χ₄ (n:ZMod 4):ℂ)*w n
  change _ = ∑' p : (↑{n : ℕ | n.Prime} : Type), g p.val
  rw [tsum_subtype {n : ℕ | n.Prime} g]
  apply tsum_congr
  intro n
  by_cases hp : n.Prime
  · have hlt := Nat.mod_lt n (by decide : 0 < 4)
    simp only [Set.indicator_of_mem (show n ∈ {n : ℕ | n.Prime} from hp),g,ZMod.χ₄_nat_eq_if_mod_four]
    rcases (show n%4 = 0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h <;>
      simp [A,Set.indicator,hp,h,show n%2=(n%4)%2 by omega]
  · simp [A,Set.indicator,hp]


/-- The two-term formula for the prime race itself, uniform in both kernel
parameters and with the multiplicities of the actual beta zeros. -/
theorem prime_race_two_terms_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ Y,
      let M := mellin (fun t => (kernel.K a r t:ℂ))
      ‖(race kernel a r (Real.exp y):ℂ) +
        (Real.exp (y/2)/(2*y):ℝ) • (M (1/2)-deriv M (1/2)/y) +
        ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
          (betaMultiplicity ρ.val:ℂ)*Complex.exp (ρ.val*y)*
          (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)‖ ≤ C*Real.exp (y/2)/y^3 := by
  obtain ⟨A,hA⟩ := prime_power_two_terms_box kernel hRH ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨B,Y,hB,hY,hS⟩ := odd_prime_square_two_terms_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨D,hD⟩ := higher_prime_power_error_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨|A|+B+|D| * 30^3,Y,by positivity,hY,?_⟩
  intro a hₐ r hᵣ y hy M
  let P := ∑' p : Nat.Primes, (ZMod.χ₄ (p.val:ZMod 4):ℂ) *
          (kernel.K a r ((p.val:ℝ)*Real.exp (-y)):ℂ)
  let S := ∑' p : Nat.Primes, if p.val = 2 then 0 else (kernel.K a r ((p.val:ℝ)^2*Real.exp (-y)):ℂ)/2
  let H := fun q : Nat.Primes × ℕ => weightedMangoldtTerm kernel a r y (q.1.val^(q.2+3))
  let Z := ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
          (betaMultiplicity ρ.val:ℂ)*Complex.exp (ρ.val*y)*(M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)
  let U := (Real.exp (y/2)/(2*y):ℝ) • (M (1/2)-deriv M (1/2)/y)
  have hp : 0 < y := by linarith
  have h := hA a hₐ r hᵣ y (hY.trans hy)
  change ‖(∑' n : ℕ, weightedMangoldtTerm kernel a r y n)+Z‖ ≤ _ at h
  rw [weightedMangoldt_split kernel (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) y] at h
  change ‖P + S + (∑' q, H q) + Z‖ ≤ _ at h
  have hs : ‖S-U‖ ≤ B*Real.exp (y/2)/y^3 := hS a hₐ r hᵣ y hy
  have hh := hD a hₐ r hᵣ y
  have ht : ‖∑' q, H q‖ ≤ |D| * 30^3*Real.exp (y/2)/y^3 := calc
    _ ≤ D*Real.exp (2/5*y) := (norm_tsum_le_tsum_norm hh.1).trans hh.2
    _ ≤ |D| * (30^3*Real.exp (y/2)/y^3) := mul_le_mul (le_abs_self _) (exponential_tail_absorb hp le_rfl)
      (Real.exp_pos _).le (abs_nonneg _)
    _ = _ := by ring
  rw [race_exp_eq_character kernel (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1)]
  change ‖P+U+Z‖ ≤ _
  rw [show P+U+Z = (P+S+(∑' q, H q)+Z)-(S-U)-(∑' q,H q) by abel]
  calc
    _ ≤ (‖P+S+(∑' q,H q)+Z‖ + ‖S-U‖) + ‖∑' q,H q‖ :=
      (norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)
    _ ≤ (A*Real.exp (y/2)/y^3 + B*Real.exp (y/2)/y^3) + |D| * 30^3*Real.exp (y/2)/y^3 :=
      add_le_add (add_le_add h hs) ht
    _ ≤ _ := by
      calc
        _ = (A+B+|D| * 30^3)*(Real.exp (y/2)/y^3) := by ring
        _ ≤ (|A|+B+|D| * 30^3)*(Real.exp (y/2)/y^3) := by gcongr; exact le_abs_self _
        _ = _ := by ring

/-- Separating the phases gives the normalized order-one bias and its first
logarithmic correction. Both zero sums are absolutely convergent. -/
theorem normalized_prime_race_two_terms_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ Y,
      let M := mellin (fun t => (kernel.K a r t:ℂ))
      let phase := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
        (betaMultiplicity ρ.val : ℂ) * Complex.exp (Complex.I * (ρ.val.im*y:ℝ))
      Summable (fun ρ => phase ρ * M ρ.val) ∧ Summable (fun ρ => phase ρ * deriv M ρ.val) ∧
      ‖(y/Real.exp (y/2):ℝ) • (race kernel a r (Real.exp y):ℂ) +
        (M (1/2)/2 + ∑' ρ, phase ρ * M ρ.val) -
        (deriv M (1/2)/2 + ∑' ρ, phase ρ * deriv M ρ.val)/y‖ ≤ C/y^2 := by
  obtain ⟨C,Y,hC,hY,h⟩ := prime_race_two_terms_box kernel hRH ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨C,Y,hC,hY,?_⟩
  intro a hₐ r hᵣ y hy M phase
  have hp : 0 < y := by linarith
  have hyc : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let E := Real.exp (y/2)
  have hE : 0 < E := Real.exp_pos _
  have hEc : (E:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have hn (ρ) : ‖phase ρ‖ = (betaMultiplicity ρ.val:ℝ) := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hb (ρ) := hbox a hₐ r hᵣ ρ 0 (by simp)
  simp only [Complex.ofReal_zero,sub_zero] at hb
  have hs : Summable (fun ρ => phase ρ * M ρ.val) := by
    apply hg.of_norm_bounded
    intro ρ
    rw [norm_mul,hn]
    apply le_trans _ (hb ρ)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [norm_nonneg (deriv M ρ.val), norm_nonneg (deriv (deriv M) ρ.val)]
  have hs' : Summable (fun ρ => phase ρ * deriv M ρ.val) := by
    apply hg.of_norm_bounded
    intro ρ
    rw [norm_mul,hn]
    apply le_trans _ (hb ρ)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [norm_nonneg (M ρ.val), norm_nonneg (deriv (deriv M) ρ.val)]
  refine ⟨hs,hs',?_⟩
  let z := (∑' ρ, phase ρ * M ρ.val) - (∑' ρ, phase ρ * deriv M ρ.val)/y
  have hz : (∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
      (betaMultiplicity ρ.val:ℂ) * Complex.exp (ρ.val*y) *
      (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)) = ((E:ℂ)/y)*z := by
    dsimp only [z]
    rw [← tsum_div_const,← hs.tsum_sub (hs'.div_const (y:ℂ)),← tsum_mul_left]
    apply tsum_congr
    intro ρ
    rw [critical_phase ρ.property.1]
    dsimp only [phase,E]
    ring
  have hh := h a hₐ r hᵣ y hy
  dsimp only at hh
  rw [hz] at hh
  have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ y/E by positivity)
  rw [← Real.norm_of_nonneg (show 0 ≤ y/E by positivity), ← norm_smul] at hscaled
  apply le_trans _ (hscaled.trans_eq (by rw [Real.norm_of_nonneg (by positivity)]; dsimp [E]; field_simp <;> ring))
  apply le_of_eq
  congr 1
  dsimp only [z,E]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [hyc, Complex.ofReal_ne_zero.mpr (Real.exp_pos (y/2)).ne'] <;> ring

end FujiiPaper
