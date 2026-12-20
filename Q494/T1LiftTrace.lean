import Q494.T1Lift

namespace Q494

/-- Only the trace polynomial of the chosen CM root remains as input. -/
theorem cm_lift_trace {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (hj : jacobiSym (-30) p = 1) :
    ∃ g c x y χ : ℤ, g*c = 30 ∧ (p : ℤ) = g*x^2 + c*y^2 ∧
      ((g = 1 ∧ χ = 1) ∨ (g = 2 ∧ χ = 1) ∨
       (g = 10 ∧ χ = -1) ∨ (g = 5 ∧ χ = -1)) ∧
      ∃ G : (ZMod (p^2))ˣ, (G : ZMod (p^2)) = (g : ZMod (p^2)) ∧
      ∃ r : ZMod (p^2), r^2 = -30 ∧
        IsUnit ((G : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r) ∧
      ∀ (T : ZMod (p^2)) (a : Fin p → ZMod (p^2)),
        (∀ i, (p : ZMod (p^2))^2 ∣ a i) →
        (let z := (χ : ZMod (p^2)) *
           ((G : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r)^2 *
           (↑(G⁻¹) : ZMod (p^2))
         z^(p+1) - T*z^p + ∑ i : Fin p, a i*z^i.val = 0) →
        T = ((χ * (4*g*x^2 - 2*(p : ℤ)) : ℤ) : ZMod (p^2)) := by
  obtain ⟨g,c,x,y,χ,hc,he,hs,hχ,⟨G,hG⟩,r,hr,hu,hn⟩ := cm_lift_of_split hp h hj
  rw [← hG] at hu hn
  refine ⟨g,c,x,y,χ,hc,he,hs,G,hG,r,hr,hu,?_⟩
  intro T a ha hz
  have hp2 : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have ht := cm_split_trace_from_polynomial G hp2 hr hn hu hχ p a ha hz
  rw [hG] at ht
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    using ht

end Q494
