import ShiftIntegration

open Set Complex MeasureTheory
namespace FujiiPaper

/-- Pointwise Mellin inversion on a positive line, uniform in the parameter box. -/
theorem scaled_kernel_bound_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ x : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ n y : ℝ, 0 < n →
      ‖(kernel.K a r (n*Real.exp (-y)):ℂ)‖ ≤ C * Real.exp (x*y) * n^(-x) := by
  obtain ⟨K,hK,hw⟩ := kernel_vertical_weight_box kernel ha₀ haa (r₁ := r₁) hr₀ hx
  let J := ∫ t : ℝ, (1+t^2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  let k : ℝ := 1/(2*Real.pi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨k*K*J,by positivity,?_⟩
  intro a hₐ r hᵣ n y hn
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) ((x:ℂ)+t*I)
  have hm (t : ℝ) : ‖M t‖ ≤ K*(1+t^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have h := hw a hₐ r hᵣ t
    rw [Complex.mk_eq_add_mul_I] at h
    change (1+t^2)*(2+|t|)*‖M t‖ ≤ K at h
    calc
      _ = (1+t^2)*1*‖M t‖ := by ring
      _ ≤ (1+t^2)*(2+|t|)*‖M t‖ := by gcongr; linarith [abs_nonneg t]
      _ ≤ _ := h
  rw [kernel_scaled_inversion kernel (σ := x) y (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) hx hn,norm_smul]
  change ‖k‖ * _ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg hk]
  have h := norm_integral_le_integral_norm (μ := volume) (fun t : ℝ => (n:ℂ)^(-((x:ℂ)+t*I))*M t*Complex.exp (((x:ℂ)+t*I)*y))
  have hi := integrable_inv_one_add_sq.const_mul (n^(-x)*K*Real.exp (x*y))
  have hb : (∫ t : ℝ, ‖(n:ℂ)^(-((x:ℂ)+t*I))*M t*Complex.exp (((x:ℂ)+t*I)*y)‖) ≤
      (n^(-x)*K*Real.exp (x*y))*J := by
    apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi ?_).trans_eq (integral_const_mul _ _)
    apply Filter.Eventually.of_forall
    intro t
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hn,Complex.neg_re,Complex.norm_exp]
    have hre : ((x:ℂ)+t*I).re=x := by simp [Complex.mul_re]
    rw [hre,show (((x:ℂ)+t*I)*(y:ℂ)).re=x*y by simp [Complex.mul_re]]
    calc
      _ ≤ n^(-x)*(K*(1+t^2)⁻¹)*Real.exp (x*y) := by gcongr; exact hm t
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (h.trans hb) hk).trans_eq (by ring)

/-- Absolute convergence of the majorant for all prime powers of degree ≥ 3. -/
theorem higher_prime_power_summable :
    Summable (fun q : Nat.Primes × ℕ => ((q.1.val:ℝ)^(q.2+3))^(-(2/5:ℝ))) := by
  let f := fun p : Nat.Primes => (p.val:ℝ)^(-(6/5:ℝ))
  let g := fun j : ℕ => ((2:ℝ)^(-(2/5:ℝ)))^j
  have hf : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(6/5:ℝ) < -1)).subtype Nat.Prime
  have hg : Summable g := summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hf.mul_of_nonneg hg (fun _ => by dsimp [f]; positivity) (fun _ => by dsimp [g]; positivity))
  intro ⟨p,j⟩
  have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.two_le
  have hpos : 0 < (p.val:ℝ) := by linarith
  change ((p.val:ℝ)^(j+3))^(-(2/5:ℝ)) ≤ f p*g j
  rw [← Real.rpow_natCast_mul hpos.le, Nat.cast_add,Nat.cast_ofNat,
    show ((j:ℝ)+3)*(-(2/5:ℝ)) = -(6/5:ℝ) + (-(2/5:ℝ))*(j:ℝ) by ring,
    Real.rpow_add hpos,Real.rpow_mul hpos.le,Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)) j

noncomputable def weightedMangoldtTerm (kernel : MellinFamily) (a r y : ℝ) (n : ℕ) : ℂ :=
  (Real.log n)⁻¹ • (((ZMod.χ₄ (n : ZMod 4) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
    (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ))

theorem higher_prime_power_error_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ,
      let term := fun q : Nat.Primes × ℕ => ‖weightedMangoldtTerm kernel a r y (q.1.val^(q.2+3))‖
      Summable term ∧ ∑' q, term q ≤ C*Real.exp (2/5*y) := by
  obtain ⟨C,hC,h⟩ := scaled_kernel_bound_box kernel ha₀ haa (r₁ := r₁) hr₀ (x := 2/5) (by norm_num)
  let w := fun q : Nat.Primes × ℕ => ((q.1.val:ℝ)^(q.2+3))^(-(2/5:ℝ))
  refine ⟨C*(∑' q, w q),?_⟩
  intro a hₐ r hᵣ y term
  have hp (q : Nat.Primes × ℕ) : term q ≤ (C*Real.exp (2/5*y))*w q := by
    let n := q.1.val^(q.2+3)
    have hn : 1 < n := one_lt_pow₀ q.1.property.one_lt (by omega)
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    have hl := Real.log_pos hn'
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    have hc : ‖(ZMod.χ₄ (n : ZMod 4) : ℂ)‖ ≤ 1 := χ.norm_le_one _
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hN := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    change ‖weightedMangoldtTerm kernel a r y n‖ ≤ _
    rw [weightedMangoldtTerm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN]
    calc
      _ ≤ (Real.log n)⁻¹*(1*Real.log n*‖(kernel.K a r ((n:ℝ)*Real.exp (-y)):ℂ)‖) := by gcongr
      _ = ‖(kernel.K a r ((n:ℝ)*Real.exp (-y)):ℂ)‖ := by field_simp
      _ ≤ _ := by simpa [w,n] using h a hₐ r hᵣ (n:ℝ) y (by linarith)
  have hs := higher_prime_power_summable.mul_left (C*Real.exp (2/5*y))
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hs
  exact ⟨ht,(ht.tsum_le_tsum hp hs).trans_eq (by rw [tsum_mul_left]; ring)⟩

theorem weightedMangoldt_prime_power (kernel : MellinFamily) (a r y : ℝ) (p : Nat.Primes)
    {k : ℕ} (hk : k ≠ 0) :
    weightedMangoldtTerm kernel a r y (p.val^k) =
      (ZMod.χ₄ ((p.val^k:ℕ) : ZMod 4) : ℂ) * (kernel.K a r ((p.val:ℝ)^k*Real.exp (-y)) : ℂ) / k := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hl : (Real.log p.val : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hp).ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [weightedMangoldtTerm, Nat.cast_pow, Real.log_pow,
    ArithmeticFunction.vonMangoldt_apply_pow hk,ArithmeticFunction.vonMangoldt_apply_prime p.property,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  have alg (K L X Y : ℂ) (hK : K ≠ 0) (hL : L ≠ 0) :
      (K*L)⁻¹*(X*L*Y) = X*Y/K := by field_simp <;> ring
  exact alg _ _ _ _ hk' hl

theorem weightedMangoldt_square (kernel : MellinFamily) (a r y : ℝ) (p : Nat.Primes) :
    weightedMangoldtTerm kernel a r y (p.val^2) =
      if p.val = 2 then 0 else (kernel.K a r ((p.val:ℝ)^2*Real.exp (-y)):ℂ)/2 := by
  rw [weightedMangoldt_prime_power kernel a r y p (by decide : (2:ℕ) ≠ 0)]
  split_ifs with h
  · simp [h,ZMod.χ₄_nat_eq_if_mod_four] <;> left <;> decide
  · have ho := p.property.odd_of_ne_two h
    have hmod : p.val % 4 = 1 ∨ p.val % 4 = 3 := by
      obtain ⟨j,hj⟩ := ho
      omega
    have hs : p.val^2 % 4 = 1 := by
      rw [Nat.pow_mod]; rcases hmod with h|h <;> rw [h]
    have hz : ((p.val^2 : ℕ) : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod (p.val^2),hs]; rfl
    rw [hz,map_one]; norm_num

/-- Exact separation of primes, squares and higher powers in the initial arithmetic sum. -/
theorem weightedMangoldt_split (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    let F := weightedMangoldtTerm kernel a r y
    ∑' n : ℕ, F n = (∑' p : Nat.Primes, (ZMod.χ₄ (p.val : ZMod 4) : ℂ)*
      (kernel.K a r ((p.val:ℝ)*Real.exp (-y)):ℂ)) +
      (∑' p : Nat.Primes, if p.val = 2 then 0 else (kernel.K a r ((p.val:ℝ)^2*Real.exp (-y)):ℂ)/2) +
      ∑' q : Nat.Primes × ℕ, F (q.1.val^(q.2+3)) := by
  intro F
  let idx := fun q : ℕ × Nat.Primes => q.2.val^(q.1+1)
  have hinj : Function.Injective idx := by
    rintro ⟨j,p⟩ ⟨k,q⟩ h
    obtain ⟨hp,hj⟩ := p.property.pow_inj q.property h
    exact Prod.ext hj (Subtype.ext hp)
  have hsupp : Function.support F ⊆ range idx := by
    intro n hn
    have hp : IsPrimePow n := by
      by_contra h
      exact hn (by simp [F,weightedMangoldtTerm,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
    obtain ⟨p,k,hp,he⟩ := (isPrimePow_iff_pow_succ n).mp hp
    exact ⟨(k,⟨p,Nat.prime_iff.mpr hp⟩),he⟩
  obtain ⟨C,hC,h⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := r) hr (x := 2) (by norm_num)
  have hi : Summable F := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left (C*Real.exp (2*y)))
    intro n
    by_cases hp : IsPrimePow n
    · obtain ⟨p,k,hp,he⟩ := (isPrimePow_iff_pow_succ n).mp hp
      let P : Nat.Primes := ⟨p,Nat.prime_iff.mpr hp⟩
      subst n
      rw [show F (p^(k+1)) = _ from weightedMangoldt_prime_power kernel a r y P (Nat.succ_ne_zero k)]
      rw [norm_div,norm_mul,Complex.norm_natCast]
      let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
      have hc : ‖(ZMod.χ₄ ((p^(k+1):ℕ) : ZMod 4) : ℂ)‖ ≤ 1 := χ.norm_le_one _
      apply le_trans (div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
      apply le_trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      rw [one_mul]
      simpa only [Nat.cast_pow,P] using h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ ((p:ℝ)^(k+1)) y (pow_pos (by exact_mod_cast P.property.pos) _)
    · simp [F,weightedMangoldtTerm,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
      positivity
  have hidx := hi.comp_injective hinj
  let row := fun k : ℕ => ∑' p : Nat.Primes, F (p.val^(k+1))
  have hrow : Summable row := hidx.prod
  have hrow' : Summable (fun k => row (k+1)) := hrow.comp_injective Nat.succ_injective
  rw [← hinj.tsum_eq hsupp]
  change (∑' q, (F ∘ idx) q) = _
  rw [hidx.tsum_prod]
  change (∑' k, row k) = _
  rw [hrow.tsum_eq_zero_add,hrow'.tsum_eq_zero_add]
  have h₁ : row 0 = ∑' p : Nat.Primes, (ZMod.χ₄ (p.val:ZMod 4):ℂ)*(kernel.K a r ((p.val:ℝ)*Real.exp (-y)):ℂ) := tsum_congr (fun p : Nat.Primes => by
    simpa [row] using weightedMangoldt_prime_power kernel a r y p (by decide : (1:ℕ) ≠ 0))
  have h₂ : row 1 = ∑' p : Nat.Primes, if p.val = 2 then 0 else (kernel.K a r ((p.val:ℝ)^2*Real.exp (-y)):ℂ)/2 := tsum_congr (fun p : Nat.Primes => weightedMangoldt_square kernel a r y p)
  rw [h₁,h₂,← add_assoc]
  congr 1
  have hh : Summable (fun q : Nat.Primes × ℕ => F (q.1.val^(q.2+3))) :=
    hi.comp_injective (fun ⟨p,j⟩ ⟨q,k⟩ he => by
      obtain ⟨hp,hj⟩ := p.property.pow_inj q.property (m := j+2) (n := k+2) he
      exact Prod.ext (Subtype.ext hp) (by omega))
  have hcomm := Summable.tsum_comm (f := fun (p : Nat.Primes) (j : ℕ) => F (p.val^(j+3))) hh
  exact hcomm.trans hh.tsum_prod.symm

end FujiiPaper
