import Q494.T1LiftTrace
import Q494.ReflectFull

namespace Q494

def SplitHeckeInput (p : ℕ) (T : ZMod (p^2)) (a : Fin p → ZMod (p^2)) : Prop :=
  T = (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff) ∧
  (∀ i, (p : ZMod (p^2))^2 ∣ a i) ∧
  ∀ g c x y χ : ℤ, g*c = 30 → (p : ℤ) = g*x^2 + c*y^2 →
    ((g = 1 ∧ χ = 1) ∨ (g = 2 ∧ χ = 1) ∨ (g = 10 ∧ χ = -1) ∨
      (g = 5 ∧ χ = -1)) →
    ∀ G : (ZMod (p^2))ˣ, (G : ZMod (p^2)) = (g : ZMod (p^2)) →
    ∀ r : ZMod (p^2), r^2 = -30 →
    IsUnit ((G : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r) →
    let z := (χ : ZMod (p^2)) *
      ((G : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r)^2 *
      (↑(G⁻¹) : ZMod (p^2))
    z^(p+1) - T*z^p + ∑ i : Fin p, a i*z^i.val = 0

private theorem jet_unit_of_trace {R : Type*} [CommRing R] {A B p d : R}
    (hp : p^2 = 0) (ht : IsUnit (d*(A-p*B))) : IsUnit A := by
  obtain ⟨w,hw⟩ := (show d*(A-p*B) ∣ (1 : R) from ht.dvd)
  have he : (A-p*B)*(d*w) = 1 := by linear_combination -hw
  apply isUnit_of_dvd_one
  refine ⟨d*w*(1-p*B*(d*w)), ?_⟩
  linear_combination -(1-p*B*(d*w))*he + (B*d*w)^2*hp

theorem split_join_form {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {T : ZMod (p^2)} {a : Fin p → ZMod (p^2)} (hi : SplitHeckeInput p T a)
    {g c x y χ : ℤ} (hg : g ∣ 10) (hc : g*c = 30)
    (hr : (p : ℤ) = g*x^2 + c*y^2)
    (hs : (g = 1 ∧ χ = 1) ∨ (g = 2 ∧ χ = 1) ∨ (g = 10 ∧ χ = -1) ∨
      (g = 5 ∧ χ = -1)) :
    (↑(p^2) : ℤ) ∣ U p - χ*(4*g*x^2-2*(p : ℤ)) ∧
      IsUnit (franelJet (p^2) p 0 franelCoeff) := by
  obtain ⟨⟨G,hG⟩,r,hr',hu,hn⟩ := cm_lift_from_form hp h hg hc hr
  rw [← hG] at hu hn
  obtain ⟨ht,ha,hroot⟩ := hi
  have hz := hroot g c x y χ hc hr hs G hG r hr' hu
  have hχ : IsUnit (χ : ZMod (p^2)) := by
    rcases hs with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> simp [e]
  have hp2 : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have he := cm_split_trace_from_polynomial G hp2 hr' hn hu hχ p a ha hz
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero, prime_U_reflection hp h, ← ht, he, hG]
    push_cast
    <;> rfl
  · apply jet_unit_of_trace (B := franelJet (p^2) p 0 logCoeff)
      (d := (36 : ZMod (p^2))^(p-1)) hp2
    rw [← ht, cm_trace_from_unit_root hp2 ((hχ.mul (hu.pow 2)).mul (G⁻¹).isUnit) p a ha hz]
    exact (hχ.mul (hu.pow 2)).mul (G⁻¹).isUnit

theorem split_join_table {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (hj : jacobiSym (-30) p = 1) {T : ZMod (p^2)} {a : Fin p → ZMod (p^2)}
    (hi : SplitHeckeInput p T a) :
    IsUnit (franelJet (p^2) p 0 franelCoeff) ∧
    ∃ x y : ℤ,
      ((p : ℤ) = x^2 + 30*y^2 ∧ jacobiSym 2 p = 1 ∧ jacobiSym (p : ℤ) 3 = 1 ∧
       jacobiSym (p : ℤ) 5 = 1 ∧ (↑(p^2) : ℤ) ∣ U p - (4*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 3*x^2 + 10*y^2 ∧ jacobiSym 2 p = -1 ∧ jacobiSym (p : ℤ) 3 = 1 ∧
       jacobiSym (p : ℤ) 5 = -1 ∧ (↑(p^2) : ℤ) ∣ U p - (12*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 2*x^2 + 15*y^2 ∧ jacobiSym 2 p = 1 ∧ jacobiSym (p : ℤ) 3 = -1 ∧
       jacobiSym (p : ℤ) 5 = -1 ∧ (↑(p^2) : ℤ) ∣ U p - (8*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 5*x^2 + 6*y^2 ∧ jacobiSym 2 p = -1 ∧ jacobiSym (p : ℤ) 3 = -1 ∧
       jacobiSym (p : ℤ) 5 = 1 ∧ (↑(p^2) : ℤ) ∣ U p - (2*(p : ℤ)-20*x^2)) := by
  obtain ⟨x,y,hr⟩ := four_forms_with_signs hp h hj
  rcases hr with ⟨he,h2,h3,h5⟩ | ⟨he,h2,h3,h5⟩ | ⟨he,h2,h3,h5⟩ | ⟨he,h2,h3,h5⟩
  · have e : (p : ℤ) = 1*x^2+30*y^2 := by simpa using he
    obtain ⟨hd,hu⟩ := split_join_form (χ := 1) hp h hi (by decide) (by decide) e (by simp)
    exact ⟨hu,x,y,Or.inl ⟨he,h2,h3,h5,by simpa using hd⟩⟩
  · obtain ⟨hd,hu⟩ := split_join_form (χ := 1) hp h hi (by decide) (by decide) he (by simp)
    refine ⟨hu,x,y,Or.inr (Or.inr (Or.inl ⟨he,h2,h3,h5,?_⟩))⟩
    norm_num at hd
    exact hd
  · have e : (p : ℤ) = 10*y^2+3*x^2 := by rw [he,add_comm]
    obtain ⟨hd,hu⟩ := split_join_form (χ := -1) hp h hi (by decide) (by decide) e (by simp)
    refine ⟨hu,x,y,Or.inr (Or.inl ⟨he,h2,h3,h5,?_⟩)⟩
    rw [show 12*x^2-2*(p : ℤ) = -1*(4*10*y^2-2*(p : ℤ)) by linarith]
    exact hd
  · obtain ⟨hd,hu⟩ := split_join_form (χ := -1) hp h hi (by decide) (by decide) he (by simp)
    refine ⟨hu,x,y,Or.inr (Or.inr (Or.inr ⟨he,h2,h3,h5,?_⟩))⟩
    rw [show 2*(p : ℤ)-20*x^2 = -1*(4*5*x^2-2*(p : ℤ)) by ring]
    exact hd

end Q494
