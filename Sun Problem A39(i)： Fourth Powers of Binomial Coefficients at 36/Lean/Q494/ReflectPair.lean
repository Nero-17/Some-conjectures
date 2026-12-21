import Q494.Defs

namespace Q494

private theorem reflection_step_nat (n l : ℕ) (hl : l < n) :
    (l+1) * n.choose (l+1) = (n-l) * n.choose l := by
  apply Nat.mul_right_cancel (show 0 < l.factorial * (n-(l+1)).factorial from
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  calc
    _ = n.choose (l+1) * (l+1).factorial * (n-(l+1)).factorial := by
      rw [Nat.factorial_succ]; ring
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hl
    _ = n.choose l * l.factorial * (n-l).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hl.le).symm
    _ = _ := by
      have h : (n-l).factorial = (n-l) * (n-(l+1)).factorial := by
        convert Nat.factorial_succ (n-(l+1)) using 2 <;> omega
      rw [h]; ring

private theorem reflection_rise_nat (j l : ℕ) :
    (l+1) * (j+l+1).choose (l+1) = (j+l+1) * (j+l).choose l := by
  apply Nat.mul_right_cancel (show 0 < l.factorial * j.factorial from
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have h := Nat.choose_mul_factorial_mul_factorial (show l+1 ≤ j+l+1 by omega)
  have k := Nat.choose_mul_factorial_mul_factorial (show l ≤ j+l by omega)
  rw [show j+l+1-(l+1) = j by omega, Nat.factorial_succ l, Nat.factorial_succ (j+l)] at h
  rw [show j+l-l = j by omega] at k
  calc
    _ = (j+l+1).choose (l+1) * ((l+1)*l.factorial) * j.factorial := by ring
    _ = _ := by rw [h, ← k]; ring

theorem reflect_choose_symm (p n l : ℕ) :
    (p-1-n+l).choose (p-1-n) = (p-1-n+l).choose l := by
  simpa using Nat.choose_symm (show l ≤ p-1-n+l by omega)

variable {R : Type*} [CommRing R]

private theorem reflection_factor (x q d e : R) (hq : q^2 = 0) (he : x * e = 1) :
    (q-x)^4 * (1-4*q*d) = x^4 * (1-4*q*(d+e)) := by
  linear_combination
    (q^2 - 4*q*x + 6*x^2 - 4*q^3*d + 16*q^2*x*d - 24*q*x^2*d + 16*x^3*d) * hq +
      4*q*x^3 * he

theorem reflect_choose_four (p n l : ℕ) (hn : n < p) (hl : l ≤ n) (H : ℕ → R)
    (hH : ∀ i < p, 0 < i → (i:R)*(H i-H (i-1)) = 1)
    (hu : ∀ i < p, 0 < i → IsUnit (i:R)) (hp : (p:R)^2=0) :
    ((p-1-n+l).choose l : R)^4 =
      (n.choose l : R)^4 * (1-4*(p:R)*(H n-H (n-l))) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ha : ((l+1:ℕ):R) * ((p-1-n+(l+1)).choose (l+1) : R) =
        ((p:R)-((n-l:ℕ):R)) * ((p-1-n+l).choose l : R) := by
      have h := reflection_rise_nat (p-1-n) l
      rw [show p-1-n+l+1 = p-(n-l) by omega] at h
      rw [← Nat.cast_sub (show n-l ≤ p by omega),
        show p-1-n+(l+1) = p-(n-l) by omega]
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) h
    have hb : ((l+1:ℕ):R) * (n.choose (l+1) : R) =
        ((n-l:ℕ):R) * (n.choose l : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (reflection_step_nat n l hl)
    have cancel : ∀ a b : R, ((l+1:ℕ):R)^4 * a = ((l+1:ℕ):R)^4 * b → a = b := by
      intro a b hab
      obtain ⟨u, he⟩ := (hu (l+1) (by omega) (by omega)).pow 4
      rw [← he] at hab
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using
        congrArg (fun x : R => (↑(u⁻¹) : R) * x) hab
    apply cancel
    rw [← mul_assoc, ← mul_pow, ← mul_pow, ha, hb, mul_pow, mul_pow, ih (by omega)]
    have hf := reflection_factor ((n-l:ℕ):R) (p:R) (H n-H (n-l))
      (H (n-l)-H (n-l-1)) hp (hH (n-l) (by omega) (by omega))
    rw [sub_add_sub_cancel, show n-l-1 = n-(l+1) by omega] at hf
    linear_combination (n.choose l : R)^4 * hf

theorem reflect_weight_pair (p n l h c : R) (hp : p^2 = 0) :
    (8*p-(4*n+1)-4*(n-2*l))* (c*(1-4*p*h)) =
      -(4*n+1)*(c*(1-4*p*h)) + 4*p*c +
      4*p*(c*(1+4*(n-2*l)*h)) - 4*(n-2*l)*c := by
  linear_combination -32*c*h * hp

end Q494
