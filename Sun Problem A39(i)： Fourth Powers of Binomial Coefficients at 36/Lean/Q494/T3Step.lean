import Q494.A39H3Full

namespace A202750
variable {R : Type*} [CommRing R]

lemma t3parts (δ : V →+ ℤ) (Q A : L R) (k : ℕ) :
    ((k : R) + 1) * ct (Q ^ k * ((Q - 1) * th δ A - th δ (Q - 1) * A)) =
      ((k : R) + 2) * ct (Q ^ (k+1) * th δ A) -
      ((k : R) + 1) * ct (Q ^ k * th δ A) := by
  have ho : th δ (1 : L R) = 0 := by
    have he := th_mul δ (1 : L R) 1
    rw [one_mul, mul_one, one_mul] at he
    linear_combination -he
  have he :
      ((k+1 : ℕ) : L R) * (Q ^ k * ((Q - 1) * th δ A - th δ (Q - 1) * A)) =
      ((k+2 : ℕ) : L R) * (Q ^ (k+1) * th δ A) -
      ((k+1 : ℕ) : L R) * (Q ^ k * th δ A) - th δ (Q ^ (k+1) * A) := by
    rw [map_sub, ho, th_mul, th_pow, pow_succ]
    push_cast
    ring
  have hc := congrArg ct he
  rw [map_sub (ct (R := R)), map_sub (ct (R := R))] at hc
  rw [ct_natCast_mul, ct_natCast_mul, ct_natCast_mul, ct_th, sub_zero] at hc
  push_cast at hc
  exact hc

lemma t3seven (P : L R) : ct (P * 7) = 7 * ct P := by
  rw [mul_comm]
  simpa using ct_natCast_mul 7 P

theorem t3step (Q A B C : L R) (k : ℕ)
    (h : ct (Q ^ k * (-Q - 7)) =
      ct (Q ^ k * ((Q - 1) * th px A - th px (Q - 1) * A)) +
      ct (Q ^ k * ((Q - 1) * th py B - th py (Q - 1) * B)) +
      ct (Q ^ k * ((Q - 1) * th pz C - th pz (Q - 1) * C))) :
    ((k : R) + 2) * ct (Q ^ (k+1) * (7 - (th px A + th py B + th pz C))) -
      ((k : R) + 1) * ct (Q ^ k * (7 - (th px A + th py B + th pz C))) =
      (8 * (k : R) + 15) * ct (Q ^ (k+1)) := by
  have hh := congrArg (fun x : R => ((k : R) + 1) * x) h
  dsimp only at hh
  rw [mul_add, mul_add, t3parts, t3parts, t3parts] at hh
  rw [show Q ^ k * (-Q - 7) = -(Q ^ (k+1)) - Q ^ k * 7 by rw [pow_succ]; ring,
    map_sub, map_neg, t3seven] at hh
  simp only [mul_sub, mul_add, map_sub, map_add, t3seven]
  linear_combination hh

end A202750
