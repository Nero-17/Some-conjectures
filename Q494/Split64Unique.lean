import Q494.Sun

namespace Q494
set_option maxHeartbeats 5000000

private theorem split64_small {p d c : ℤ} (hp : 0 < p) (hd : p ∣ d)
    (he : p^2 = c^2 + 30*d^2) : d = 0 := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : k = 0
  · rw [hk, mul_zero]
  have hk2 : 0 < k^2 := sq_pos_of_ne_zero hk
  have h1 : 1 ≤ k^2 := by omega
  rw [mul_pow] at he
  nlinarith [sq_pos_of_ne_zero hp.ne', sq_nonneg c, mul_le_mul_of_nonneg_left h1 (sq_nonneg p)]

theorem split64_unique {p : ℕ} (hp : p.Prime) {a b x y u v : ℤ}
    (ha : 0 < a) (hlt : a < p) (hab : a*b = 30)
    (hx : (p : ℤ) = a*x^2 + b*y^2) (hu : (p : ℤ) = a*u^2 + b*v^2) :
    x^2 = u^2 ∧ y^2 = v^2 := by
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have pp := Nat.prime_iff_prime_int.mp hp
  have hn : ¬ (p : ℤ) ∣ a := fun h => (not_le.mpr hlt) (Int.le_of_dvd ha h)
  have he : a * ((x*v-y*u)*(x*v+y*u)) = (p : ℤ)*(v^2-y^2) := by
    linear_combination -v^2 * hx + y^2 * hu
  have hd := (pp.dvd_or_dvd (show (p : ℤ) ∣ a * ((x*v-y*u)*(x*v+y*u)) from
    ⟨_,he⟩)).resolve_left hn
  have hz : (x*v-y*u)*(x*v+y*u) = 0 := by
    rcases pp.dvd_or_dvd hd with hm | hm
    · apply mul_eq_zero.mpr
      left
      apply split64_small (c := a*x*u+b*y*v) hp0 hm
      rw [← hab, pow_two (p : ℤ)]
      calc
        _ = (a*x^2+b*y^2)*(a*u^2+b*v^2) := congrArg₂ (· * ·) hx hu
        _ = _ := by ring
    · apply mul_eq_zero.mpr
      right
      apply split64_small (c := a*x*u-b*y*v) hp0 hm
      rw [← hab, pow_two (p : ℤ)]
      calc
        _ = (a*x^2+b*y^2)*(a*u^2+b*v^2) := congrArg₂ (· * ·) hx hu
        _ = _ := by ring
  rw [hz, mul_zero] at he
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hp0.ne')
  rw [hv] at hu
  exact ⟨mul_left_cancel₀ ha.ne' (add_right_cancel (hx.symm.trans hu)), hv.symm⟩

private theorem split64_symbol {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hlt : m < p) (a x : ℤ)
    (h : (p : ℤ) % m = (a*x^2) % (m : ℤ)) :
    jacobiSym (p : ℤ) m = jacobiSym a m := by
  have hn : jacobiSym (p : ℤ) m ≠ 0 := by
    apply jacobiSym.ne_zero
    rw [Int.gcd_natCast_natCast]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt)
  have he := jacobiSym.mod_left' (b := m) h
  rw [jacobiSym.mul_left, jacobiSym.pow_left] at he
  rcases jacobiSym.trichotomy x m with hx | hx | hx <;>
    simp [hx] at he <;> first | exact he | exact (hn he).elim

theorem SunSplit.forall_repr {p : ℕ} (h : SunSplit p) (hp : p.Prime) (hlt : 5 < p)
    (x y : ℤ) :
    ((p : ℤ) = x^2 + 30*y^2 → (↑(p^2) : ℤ) ∣ U p - (4*x^2-2*(p : ℤ))) ∧
    ((p : ℤ) = 3*x^2 + 10*y^2 → (↑(p^2) : ℤ) ∣ U p - (12*x^2-2*(p : ℤ))) ∧
    ((p : ℤ) = 2*x^2 + 15*y^2 → (↑(p^2) : ℤ) ∣ U p - (8*x^2-2*(p : ℤ))) ∧
    ((p : ℤ) = 5*x^2 + 6*y^2 → (↑(p^2) : ℤ) ∣ U p - (2*(p : ℤ)-20*x^2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    have h3 := split64_symbol (m := 3) hp (by decide) (by omega) 1 x
      (by rw [hx]; norm_num <;> omega)
    have h5 := split64_symbol (m := 5) hp (by decide) (by omega) 1 x
      (by rw [hx]; norm_num <;> omega)
    norm_num at h3 h5
    obtain ⟨u,v,hs⟩ := h
    rcases hs with ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ |
      ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ <;> try omega
    have he := split64_unique (a := 1) (b := 30) (x := x) (y := y) (u := u) (v := v)
      hp (by decide) (by omega) (by decide) (by simpa only [one_mul] using hx) (by simpa only [one_mul] using hu)
    rw [he.1]
    exact hd
  · intro hx
    have h3 := split64_symbol (m := 3) hp (by decide) (by omega) 10 y
      (by rw [hx]; norm_num <;> omega)
    have h5 := split64_symbol (m := 5) hp (by decide) (by omega) 3 x
      (by rw [hx]; norm_num <;> omega)
    norm_num at h3 h5
    obtain ⟨u,v,hs⟩ := h
    rcases hs with ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ |
      ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ <;> try omega
    have he := split64_unique (a := 3) (b := 10) (x := x) (y := y) (u := u) (v := v)
      hp (by decide) (by omega) (by decide) hx hu
    rw [he.1]
    exact hd
  · intro hx
    have h3 := split64_symbol (m := 3) hp (by decide) (by omega) 2 x
      (by rw [hx]; norm_num <;> omega)
    have h5 := split64_symbol (m := 5) hp (by decide) (by omega) 2 x
      (by rw [hx]; norm_num <;> omega)
    norm_num at h3 h5
    obtain ⟨u,v,hs⟩ := h
    rcases hs with ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ |
      ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ <;> try omega
    have he := split64_unique (a := 2) (b := 15) (x := x) (y := y) (u := u) (v := v)
      hp (by decide) (by omega) (by decide) hx hu
    rw [he.1]
    exact hd
  · intro hx
    have h3 := split64_symbol (m := 3) hp (by decide) (by omega) 5 x
      (by rw [hx]; norm_num <;> omega)
    have h5 := split64_symbol (m := 5) hp (by decide) (by omega) 6 y
      (by rw [hx]; norm_num <;> omega)
    norm_num at h3 h5
    obtain ⟨u,v,hs⟩ := h
    rcases hs with ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ |
      ⟨hu,_,hu3,hu5,hd⟩ | ⟨hu,_,hu3,hu5,hd⟩ <;> try omega
    have he := split64_unique (a := 5) (b := 6) (x := x) (y := y) (u := u) (v := v)
      hp (by decide) (by omega) (by decide) hx hu
    rw [he.1]
    exact hd

#print axioms SunSplit.forall_repr
end Q494
