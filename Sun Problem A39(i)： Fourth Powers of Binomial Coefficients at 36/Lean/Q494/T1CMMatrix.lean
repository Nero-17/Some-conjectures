import Q494.T1CMArithmetic

namespace Q494

def InW10 (g : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = g ∧ g ∣ M 0 0 ∧ g ∣ M 1 1 ∧ 10 ∣ M 1 0

def cmHeckeRep (p j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1,j;0,p]

private theorem cm_small_nonzero {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (30 : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt hn hlt ((ZMod.natCast_eq_zero_iff n p).mp e)
  have h2 := hn 2 (by decide) (by omega)
  have h3 := hn 3 (by decide) (by omega)
  have h5 := hn 5 (by decide) (by omega)
  norm_num at h2 h3 h5
  rw [show (30 : ZMod p) = 2*3*5 by norm_num]
  exact mul_ne_zero (mul_ne_zero h2 h3) h5

theorem cm_factorization {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {g c x y : ℤ} (hg : g ∣ 10) (hc : g*c = 30)
    (hr : (p : ℤ) = g*x^2 + c*y^2) :
    ¬ (p : ℤ) ∣ g*x ∧ ¬ (p : ℤ) ∣ g ∧
    ∃ j b d : ℤ, 0 ≤ j ∧ j < p ∧
      -3*y - g*x*j = p*b ∧ g*x - 10*y*j = p*d ∧
      InW10 g !![g*x,b;10*y,d] ∧
      cmMatrix g x y = !![g*x,b;10*y,d] * cmHeckeRep p j := by
  letI : Fact p.Prime := ⟨hp⟩
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h30 : ¬ (p : ℤ) ∣ 30 := by
    intro e
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e
    exact cm_small_nonzero hp h (by simpa using he)
  have ng : ¬ (p : ℤ) ∣ g := fun e => h30 (hc ▸ dvd_mul_of_dvd_left e c)
  have nc : ¬ (p : ℤ) ∣ c := fun e => h30 (hc ▸ dvd_mul_of_dvd_right e g)
  have nx : ¬ (p : ℤ) ∣ g*x := by
    intro e
    have ex := (pp.dvd_or_dvd e).resolve_left ng
    have ey : (p : ℤ) ∣ c*y^2 := by
      rw [show c*y^2 = (p : ℤ) - g*x^2 by linarith]
      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right (dvd_pow ex (by decide : 2 ≠ 0)) _)
    have dy := pp.dvd_of_dvd_pow ((pp.dvd_or_dvd ey).resolve_left nc)
    obtain ⟨u, hu⟩ := ex
    obtain ⟨v, hv⟩ := dy
    have he : (p : ℤ)*1 = p*(p*(g*u^2+c*v^2)) := by
      rw [hu,hv] at hr
      linear_combination hr
    exact pp.not_unit (isUnit_of_dvd_one ⟨_, (mul_left_cancel₀ pn he)⟩)
  have hn : ((g*x : ℤ) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp nx
  let z : ZMod p := ((-3*y : ℤ) : ZMod p) / ((g*x : ℤ) : ZMod p)
  let j : ℤ := z.val
  have hj : (j : ZMod p) = z := by simp [j]
  have hb : (p : ℤ) ∣ -3*y - g*x*j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, Int.cast_mul (g*x) j, hj, sub_eq_zero]
    exact (mul_div_cancel₀ _ hn).symm
  obtain ⟨b,hb⟩ := hb
  have hd : (p : ℤ) ∣ g*x - 10*y*j := by
    suffices e : (p : ℤ) ∣ g*x*(g*x - 10*y*j) from (pp.dvd_or_dvd e).resolve_left nx
    refine ⟨g+10*y*b, ?_⟩
    linear_combination -g*hr - y^2*hc + 10*y*hb
  obtain ⟨d,hd⟩ := hd
  have he : cmMatrix g x y = !![g*x,b;10*y,d] * cmHeckeRep p j := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [cmMatrix, cmHeckeRep, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  have det := cmMatrix_det_general hc hr
  rw [he, Matrix.det_mul, show (cmHeckeRep p j).det = p by
    simp [cmHeckeRep, Matrix.det_fin_two]] at det
  have hdet := mul_right_cancel₀ pn det
  have gd : g ∣ d := by
    have he' : g ∣ (p : ℤ)*d := by
      rw [← hd]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _)
    obtain ⟨w, hw⟩ := he'
    have dw := (pp.dvd_or_dvd (show (p : ℤ) ∣ g*w from ⟨d, hw.symm⟩)).resolve_left ng
    obtain ⟨v, hv⟩ := dw
    exact ⟨v, mul_left_cancel₀ pn (by rw [hw,hv]; ring)⟩
  refine ⟨nx, ng, j, b, d, by unfold j; positivity, ?_, hb, hd, ?_, he⟩
  · unfold j
    exact_mod_cast z.val_lt
  · exact ⟨hdet, dvd_mul_right _ _, gd, dvd_mul_right _ _⟩

theorem inW10_left_quotient {g : ℤ} (hg : g ∣ 10) (hn : g ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (ha : InW10 g A) (hb : InW10 g B) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ 10 ∣ U 1 0 ∧ A = U * B := by
  obtain ⟨da, ⟨a,ha⟩, ⟨d,hd⟩, ⟨c,hc⟩⟩ := ha
  obtain ⟨db, ⟨e,he⟩, ⟨k,hk⟩, ⟨i,hi⟩⟩ := hb
  obtain ⟨s,hs⟩ := hg
  let U : Matrix (Fin 2) (Fin 2) ℤ :=
    !![g*a*k - s*A 0 1*i, A 0 1*e - a*B 0 1;
       10*(c*k-d*i), g*d*e - s*c*B 0 1]
  have hdet : g*e*k - s*i*B 0 1 = 1 := by
    apply mul_left_cancel₀ hn
    rw [Matrix.det_fin_two, he, hk, hi] at db
    linear_combination db + i * B 0 1 * hs
  have hmul : A = U * B := by
    ext r t
    fin_cases r <;> fin_cases t <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, ha,hd,hc,he,hk,hi]
    · linear_combination -g*a*hdet - (A 0 1*e*i-a*i*B 0 1)*hs
    · linear_combination -A 0 1*hdet
    · linear_combination -10*c*hdet
    · linear_combination -g*d*hdet + (d*i*B 0 1-c*k*B 0 1)*hs
  refine ⟨U, ?_, ⟨c*k-d*i, rfl⟩, hmul⟩
  rw [hmul, Matrix.det_mul, db] at da
  exact mul_right_cancel₀ hn (da.trans (one_mul g).symm)

end Q494
