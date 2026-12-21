import EffectiveCubes
import PrimeRaceFormula

open Real
namespace FujiiPaper

/-- Each consecutive even and odd prime power has nonnegative combined weight
in the first-order logarithm of the mod-four L-function. -/
theorem even_odd_power_pair_nonneg (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (y : ℝ) (p : Nat.Primes) (j : ℕ) :
    0 ≤ (weightedMangoldtTerm kernel a 1 y (p.val^(2*(j+1)))).re +
      (weightedMangoldtTerm kernel a 1 y (p.val^(2*(j+1)+1))).re := by
  let k := 2*(j+1)
  have hk : 0 < k := by dsimp [k]; omega
  let w := fun n : ℕ => kernel.K a 1 ((p.val:ℝ)^n * exp (-y)) / n
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_lt.le
  have ht (n : ℕ) : 0 < (p.val:ℝ)^n * exp (-y) := by positivity
  have hw : 0 ≤ w (k+1) := div_nonneg (kernel.positive _ _ _ ha one_pos (ht _)).le (by positivity)
  have hle : w (k+1) ≤ w k := by
    dsimp only [w]
    apply div_le_div₀ (kernel.positive _ _ _ ha one_pos (ht _)).le _ (by exact_mod_cast hk) (by norm_num)
    rw [first_order_kernel_eq kernel ha (ht _),first_order_kernel_eq kernel ha (ht _)]
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact rpow_le_rpow (ht _).le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp (Nat.le_succ k)) (exp_pos _).le) ha.le
  have repr (n : ℕ) (hn : n ≠ 0) :
      (weightedMangoldtTerm kernel a 1 y (p.val^n)).re =
        ((ZMod.χ₄ (p.val : ZMod 4) : ℤ) : ℝ)^n * w n := by
    rw [weightedMangoldt_prime_power kernel a 1 y p hn, Nat.cast_pow, map_pow]
    change ((↑((ZMod.χ₄ (p.val : ZMod 4)) ^ n) : ℂ) *
      (↑(kernel.K a 1 ((p.val:ℝ)^n * exp (-y))) : ℂ) / n).re = _
    rw [Int.cast_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [w, mul_div_assoc]
  change 0 ≤ (weightedMangoldtTerm kernel a 1 y (p.val^k)).re + _
  rw [repr k hk.ne',repr (k+1) (Nat.succ_ne_zero k)]
  have hc : ZMod.χ₄ (p.val : ZMod 4) = 0 ∨ ZMod.χ₄ (p.val : ZMod 4) = 1 ∨
      ZMod.χ₄ (p.val : ZMod 4) = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> simp
  rcases hc with h|h|h
  · simp [h,hk.ne']
  · simp [h]; linarith
  · have he : Even k := ⟨j+1, by dsimp [k]; omega⟩
    simp [h,pow_succ,he.neg_one_pow]; linarith

/-- In the absolutely convergent prime-power expansion the entire tail of
degree at least three is bounded below by its cubic contribution. -/
theorem cubic_le_higher_power_tail (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∑' p : Nat.Primes, (weightedMangoldtTerm kernel a 1 y (p.val^3)).re) ≤
      (∑' q : Nat.Primes × ℕ, weightedMangoldtTerm kernel a 1 y (q.1.val^(q.2+3))).re := by
  let f := fun q : Nat.Primes × ℕ => weightedMangoldtTerm kernel a 1 y (q.1.val^(q.2+3))
  obtain ⟨_,bound⟩ := higher_prime_power_error_box kernel ha le_rfl (r₁ := 1) one_pos
  have hs : Summable f := Summable.of_norm (bound a ⟨le_rfl,le_rfl⟩ 1 ⟨le_rfl,le_rfl⟩ y).1
  have hr : Summable (fun q => (f q).re) := (Complex.reCLM.hasSum hs.hasSum).summable
  change _ ≤ (∑' q, f q).re
  rw [Complex.re_tsum hs,hr.tsum_prod]
  change (∑' p : Nat.Primes, (f (p,0)).re) ≤ _
  apply Summable.tsum_le_tsum _ _ hr.prod
  · intro p
    let g := fun n : ℕ => (f (p,n+1)).re
    have hrow := hr.prod_factor p
    have hg : Summable g := hrow.comp_injective Nat.succ_injective
    have he : Summable (fun n => g (2*n)) := hg.comp_injective (by intro i j h; change 2*i = 2*j at h; omega)
    have ho : Summable (fun n => g (2*n+1)) := hg.comp_injective (by intro i j h; change 2*i+1 = 2*j+1 at h; omega)
    have hnn : 0 ≤ ∑' n, g n := by
      rw [← tsum_even_add_odd he ho,← he.tsum_add ho]
      apply tsum_nonneg
      intro n
      simpa only [g,f,show 2*n+1+3=2*((n+1)+1) by omega,
        show 2*n+1+1+3=2*((n+1)+1)+1 by omega] using
        even_odd_power_pair_nonneg kernel ha y p (n+1)
    rw [hrow.tsum_eq_zero_add]
    exact le_add_of_nonneg_right hnn
  · have hi : Function.Injective (fun p : Nat.Primes => (p,(0:ℕ))) := fun _ _ h => congrArg Prod.fst h
    change Summable (fun p : Nat.Primes => (f (p,0)).re)
    exact hr.comp_injective hi

private theorem cubic_term_scaled (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) (y : ℝ) (p : Nat.Primes) :
      weightedMangoldtTerm kernel a 1 y (p.val^3) =
        ((ZMod.χ₄ (p.val:ZMod 4):ℂ) * (kernel.K (3*a) 1 ((p.val:ℝ)*exp (-(y/3))) : ℂ))/3 := by
    have ha' : 0 < 3*a := by positivity
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have hc : (ZMod.χ₄ (p.val:ZMod 4))^3 = ZMod.χ₄ (p.val:ZMod 4) := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
    rw [weightedMangoldt_prime_power kernel a 1 y p (by decide : (3:ℕ) ≠ 0),Nat.cast_pow,map_pow,hc]
    rw [first_order_kernel_eq kernel ha (show 0 < (p.val:ℝ)^3*exp (-y) by positivity),
      first_order_kernel_eq kernel ha' (show 0 < (p.val:ℝ)*exp (-(y/3)) by positivity)]
    have hpow : exp (-(y/3))^3 = exp (-y) := by rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only
    rw [rpow_mul (by positivity : 0 ≤ (p.val:ℝ)*exp (-(y/3))),rpow_ofNat,mul_pow,hpow]
    <;> norm_num

private theorem summable_cubic_slice (F : ℕ → ℂ)
    (hs : Summable (fun q : Nat.Primes × ℕ => ‖F (q.1.val^(q.2+3))‖)) :
    Summable (fun p : Nat.Primes => F (p.val^3)) := by
  have hi : Function.Injective (fun p : Nat.Primes => (p,(0:ℕ))) := fun _ _ h => congrArg Prod.fst h
  have hz := hs.comp_injective hi
  apply Summable.of_norm
  convert hz using 1

private theorem cubic_summable (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Summable (fun p : Nat.Primes => weightedMangoldtTerm kernel a 1 y (p.val^3)) := by
  obtain ⟨_,bound⟩ := higher_prime_power_error_box kernel ha le_rfl (r₁ := 1) one_pos
  exact summable_cubic_slice (weightedMangoldtTerm kernel a 1 y)
    (bound a ⟨le_rfl,le_rfl⟩ 1 ⟨le_rfl,le_rfl⟩ y).1

/-- The signed cubic contribution is the first-order race at exponent (3a)
and logarithmic scale (y/3), divided by three. -/
theorem cubic_eq_rescaled_race (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∑' p : Nat.Primes, (weightedMangoldtTerm kernel a 1 y (p.val^3)).re) =
      race kernel (3*a) 1 (exp (y/3)) / 3 := by
  have ha' : 0 < 3*a := by positivity
  let w := fun p : Nat.Primes => (ZMod.χ₄ (p.val:ZMod 4):ℂ) *
    (kernel.K (3*a) 1 ((p.val:ℝ)*exp (-(y/3))) : ℂ)
  have sumEq : (∑' p : Nat.Primes, weightedMangoldtTerm kernel a 1 y (p.val^3)) =
      (race kernel (3*a) 1 (exp (y/3)):ℂ)/3 := calc
    _ = ∑' p, w p/3 := tsum_congr (cubic_term_scaled kernel ha y)
    _ = (∑' p, w p)/3 := tsum_div_const
    _ = _ := congrArg (fun z : ℂ => z/3) (race_exp_eq_character kernel ha' one_pos (y/3)).symm
  calc
    _ = _ := (Complex.re_tsum (cubic_summable kernel ha y)).symm
    _ = _ := congrArg Complex.re sumEq
    _ = _ := by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]

theorem higher_power_tail_effective_lower (kernel : MellinFamily) {a y : ℝ} (ha : 10 ≤ a)
    (hy : log 1000000 ≤ y) :
    (9.69 - (2*exp (y/3)/15+2))/3 <
      (∑' q : Nat.Primes × ℕ, weightedMangoldtTerm kernel a 1 y (q.1.val^(q.2+3))).re := by
  have he : 100 ≤ exp (y/3) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<100)]
    have hlog : log 1000000 = 3*log 100 := by
      rw [show (1000000:ℝ)=100^3 by norm_num,Real.log_pow]; norm_num
    linarith
  have h := sharp_race_cube_scale_lower kernel (b := 3*a) (by linarith) he
  have htail := cubic_le_higher_power_tail kernel (by linarith : 0 < a) y
  rw [cubic_eq_rescaled_race kernel (by linarith) y] at htail
  linarith

end FujiiPaper
