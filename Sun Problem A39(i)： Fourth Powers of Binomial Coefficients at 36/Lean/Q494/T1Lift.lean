import Q494.T1CMMatrix
import Q494.T1Conjugate
import Q494.T1RepresentSigns

namespace Q494

private theorem cm_solve_mod {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (t : ℤ) : ∃ s : ℤ, (p : ℤ) ∣ a*s - t := by
  letI : Fact p.Prime := ⟨hp⟩
  have h : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha
  let z : ZMod p := (t : ZMod p) / (a : ZMod p)
  refine ⟨(z.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact mul_div_cancel₀ _ h

theorem cm_unit_mod_square {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p^2)) := by
  obtain ⟨s, k, hk⟩ := cm_solve_mod hp ha 1
  apply isUnit_of_dvd_one
  refine ⟨((s * (1 - (p : ℤ)*k) : ℤ) : ZMod (p^2)), ?_⟩
  rw [← Int.cast_mul, ← Int.cast_one (R := ZMod (p^2)), ← sub_eq_zero, ← Int.cast_sub]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨k^2, ?_⟩
  rw [Nat.cast_pow]
  linear_combination ((p : ℤ)*k - 1)*hk

theorem cm_lift_sqrt {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hb : (p : ℤ) ∣ b^2 + 30) (hd : ¬ (p : ℤ) ∣ 2*b) :
    ∃ s : ℤ, (((b + (p : ℤ)*s : ℤ) : ZMod (p^2)))^2 = -30 := by
  obtain ⟨k,hk⟩ := hb
  obtain ⟨s,w,hw⟩ := cm_solve_mod hp hd (-k)
  refine ⟨s, ?_⟩
  have he : (↑(p^2) : ℤ) ∣ (b+(p : ℤ)*s)^2 + 30 := by
    refine ⟨w+s^2, ?_⟩
    rw [Nat.cast_pow]
    linear_combination hk + (p : ℤ)*hw
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr he
  rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The very same Hecke index j gives b = 10j and fixes the unit sign. -/
theorem cm_lift_from_form {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {g c x y : ℤ} (hg : g ∣ 10) (hc : g*c = 30)
    (hr : (p : ℤ) = g*x^2 + c*y^2) :
    IsUnit (g : ZMod (p^2)) ∧
    ∃ r : ZMod (p^2), r^2 = -30 ∧ IsUnit ((g : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r) ∧
      (g : ZMod (p^2))^2*(x : ZMod (p^2))^2 + 30*(y : ZMod (p^2))^2 = (g : ZMod (p^2))*(p : ZMod (p^2)) := by
  obtain ⟨nx, ng, j, a, d, _, _, ha, hd, _, _⟩ := cm_factorization hp h hg hc hr
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have n2 : ¬ (p : ℤ) ∣ 2 := by
    intro he
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) he
    omega
  have nb : ¬ (p : ℤ) ∣ 10*j := by
    intro he
    apply nx
    obtain ⟨k,hk⟩ := he
    exact ⟨d+y*k, by linear_combination hd + y*hk⟩
  have hb : (p : ℤ) ∣ (10*j)^2 + 30 := by
    have he : (p : ℤ) ∣ g*x*((10*j)^2 + 30) := by
      refine ⟨30*d - 100*j*a, ?_⟩
      linear_combination 30*hd - 100*j*ha
    exact (pp.dvd_or_dvd he).resolve_left nx
  obtain ⟨s,hs⟩ := cm_lift_sqrt hp hb (fun e => nb ((pp.dvd_or_dvd e).resolve_left n2))
  refine ⟨cm_unit_mod_square hp ng, ((10*j+(p : ℤ)*s : ℤ) : ZMod (p^2)), hs, ?_, ?_⟩
  · rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add]
    apply cm_unit_mod_square hp
    intro he
    have hz : (p : ℤ) ∣ 2*(g*x) := by
      obtain ⟨k,hk⟩ := he
      exact ⟨k+d-y*s, by linear_combination hk + hd⟩
    exact nx ((pp.dvd_or_dvd hz).resolve_left n2)
  · have he : g^2*x^2 + 30*y^2 = g*(p : ℤ) := by
      linear_combination -g*hr - y^2*hc
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      using congrArg (fun z : ℤ => (z : ZMod (p^2))) he

/-- Select the matrix label and the signed trace using the actual splitting symbol. -/
theorem cm_lift_of_split {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (hj : jacobiSym (-30) p = 1) :
    ∃ g c x y χ : ℤ, g*c = 30 ∧ (p : ℤ) = g*x^2 + c*y^2 ∧
      ((g = 1 ∧ χ = 1) ∨ (g = 2 ∧ χ = 1) ∨
       (g = 10 ∧ χ = -1) ∨ (g = 5 ∧ χ = -1)) ∧
      IsUnit (χ : ZMod (p^2)) ∧ IsUnit (g : ZMod (p^2)) ∧
      ∃ r : ZMod (p^2), r^2 = -30 ∧ IsUnit ((g : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r) ∧
        (g : ZMod (p^2))^2*(x : ZMod (p^2))^2 + 30*(y : ZMod (p^2))^2 = (g : ZMod (p^2))*(p : ZMod (p^2)) := by
  obtain ⟨x,y,hr⟩ := four_forms_with_signs hp h hj
  rcases hr with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · have e : (p : ℤ) = 1*x^2 + 30*y^2 := by simpa using he
    exact ⟨1,30,x,y,1,by decide,e,by simp,by simp,
      cm_lift_from_form hp h (by decide) (by decide) e⟩
  · exact ⟨2,15,x,y,1,by decide,he,by simp,by simp,
      cm_lift_from_form hp h (by decide) (by decide) he⟩
  · have e : (p : ℤ) = 10*y^2 + 3*x^2 := by rw [he, add_comm]
    exact ⟨10,3,y,x,-1,by decide,e,by simp,by simp,
      cm_lift_from_form hp h (by decide) (by decide) e⟩
  · exact ⟨5,6,x,y,-1,by decide,he,by simp,by simp,
      cm_lift_from_form hp h (by decide) (by decide) he⟩

end Q494
