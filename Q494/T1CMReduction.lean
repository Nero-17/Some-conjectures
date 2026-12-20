import Q494.T1CMArithmetic
import Q494.T1SixUnit

namespace Q494.Modular

noncomputable section

def cmSixRing : Subring ℂ :=
  Subring.closure ({cmRadical, (6 : ℂ)⁻¹} : Set ℂ)

def cmSixRadical : cmSixRing :=
  ⟨cmRadical, Subring.subset_closure (by simp)⟩

variable {R : Type*} [CommRing R]

private def cmGraph (r : R) (z : ℂ) (w : R) : Prop :=
  ∃ (a b : ℤ) (n : ℕ), z * 6 ^ n = a + b * cmRadical ∧ w * 6 ^ n = a + b * r

private theorem coordAdd {A : Type*} [CommRing A] {x y t : A}
    {a b c d : ℤ} {n m : ℕ} (h : x * 6 ^ n = a + b * t)
    (k : y * 6 ^ m = c + d * t) :
    (x + y) * 6 ^ (n + m) =
      ((↑(a * 6 ^ m + c * 6 ^ n) : A)) + (↑(b * 6 ^ m + d * 6 ^ n) : A) * t := by
  push_cast
  rw [pow_add]
  linear_combination 6 ^ m * h + 6 ^ n * k

private theorem coordMul {A : Type*} [CommRing A] {x y t : A}
    {a b c d : ℤ} {n m : ℕ} (ht : t ^ 2 = -30)
    (h : x * 6 ^ n = a + b * t) (k : y * 6 ^ m = c + d * t) :
    (x * y) * 6 ^ (n + m) =
      (↑(a * c - 30 * b * d) : A) + (↑(a * d + b * c) : A) * t := by
  push_cast
  rw [pow_add]
  linear_combination (y * 6 ^ m) * h + (a + b * t) * k + (b * d : A) * ht

private theorem graphAdd {r : R} {x y : ℂ} {u v : R}
    (h : cmGraph r x u) (k : cmGraph r y v) : cmGraph r (x + y) (u + v) := by
  obtain ⟨a,b,n,h,h'⟩ := h
  obtain ⟨c,d,m,k,k'⟩ := k
  exact ⟨_, _, _, coordAdd h k, coordAdd h' k'⟩

private theorem graphNeg {r : R} {x : ℂ} {u : R}
    (h : cmGraph r x u) : cmGraph r (-x) (-u) := by
  obtain ⟨a,b,n,h,h'⟩ := h
  refine ⟨-a,-b,n, ?_, ?_⟩
  · rw [neg_mul,h]
    push_cast
    ring
  · rw [neg_mul,h']
    push_cast
    ring

private theorem graphMul {r : R} (hr : r ^ 2 = -30) {x y : ℂ} {u v : R}
    (h : cmGraph r x u) (k : cmGraph r y v) : cmGraph r (x * y) (u * v) := by
  obtain ⟨a,b,n,h,h'⟩ := h
  obtain ⟨c,d,m,k,k'⟩ := k
  exact ⟨_, _, _, coordMul cmRadical_sq h k, coordMul hr h' k'⟩

private theorem graphZero (r : R) : cmGraph r 0 0 :=
  ⟨0,0,0, by simp, by simp⟩

private theorem graphOne (r : R) : cmGraph r 1 1 :=
  ⟨1,0,0, by simp, by simp⟩

private theorem graphRad (r : R) : cmGraph r cmRadical r :=
  ⟨0,1,0, by simp, by simp⟩

private theorem graphUnique {r : R} (hu : IsUnit (6 : R)) {z : ℂ} {u v : R}
    (h : cmGraph r z u) (k : cmGraph r z v) : u = v := by
  have hz := graphAdd h (graphNeg k)
  rw [add_neg_cancel] at hz
  obtain ⟨a,b,n,hz,hw⟩ := hz
  rw [zero_mul] at hz
  have hn : (a : ℂ) ^ 2 + 30 * (b : ℂ) ^ 2 = 0 := by
    linear_combination ((b : ℂ) * cmRadical - a) * hz + (b : ℂ)^2 * cmRadical_sq
  have hi : a ^ 2 + 30 * b ^ 2 = 0 := by exact_mod_cast hn
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply (hu.pow n).mul_left_cancel
  simpa [ha,hb,mul_comm] using hw

theorem cmReductionAux (r : R) (hr : r ^ 2 = -30) (hu : IsUnit (6 : R)) :
    ∃ f : cmSixRing →+* R, f cmSixRadical = r := by
  let S : Subring ℂ :=
    { carrier := {z | ∃ w, cmGraph r z w}
      zero_mem' := ⟨_, graphZero r⟩
      one_mem' := ⟨_, graphOne r⟩
      neg_mem' := by
        rintro x ⟨u,h⟩
        exact ⟨_, graphNeg h⟩
      add_mem' := by
        rintro x y ⟨u,h⟩ ⟨v,k⟩
        exact ⟨_, graphAdd h k⟩
      mul_mem' := by
        rintro x y ⟨u,h⟩ ⟨v,k⟩
        exact ⟨_, graphMul hr h k⟩ }
  have hs : cmSixRing ≤ S := by
    apply Subring.closure_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, graphRad r⟩
    · obtain ⟨u,hu'⟩ := hu
      refine ⟨(↑(u⁻¹) : R), 1, 0, 1, by norm_num, ?_⟩
      simp [← hu']
  have hex (z : cmSixRing) : ∃ w, cmGraph r z.val w := hs z.property
  choose f hf using hex
  let F : cmSixRing →+* R :=
    { toFun := f
      map_zero' := graphUnique hu (hf 0) (graphZero r)
      map_one' := graphUnique hu (hf 1) (graphOne r)
      map_add' := fun x y => graphUnique hu (hf (x+y)) (graphAdd (hf x) (hf y))
      map_mul' := fun x y => graphUnique hu (hf (x*y)) (graphMul hr (hf x) (hf y)) }
  exact ⟨F, graphUnique hu (hf cmSixRadical) (graphRad r)⟩

theorem cmReduction (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (r : ZMod (p ^ 2)) (hr : r ^ 2 = -30) :
    ∃ f : cmSixRing →+* ZMod (p ^ 2), f cmSixRadical = r :=
  cmReductionAux r hr (cmSixUnit p hp)

end
end Q494.Modular
