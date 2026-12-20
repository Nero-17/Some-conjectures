import Mathlib

namespace Q494

private def elliptic71Form (a b c x y : ℤ) : ℤ :=
  c*x^2-2*a*x*y-b*y^2

private theorem elliptic71_minimum (a b c : ℤ) (hc : 0 < c) :
    ∃ x y : ℤ, 0 < elliptic71Form a b c x y ∧
      ∀ u v : ℤ, 0 < elliptic71Form a b c u v →
        elliptic71Form a b c x y ≤ elliptic71Form a b c u v := by
  classical
  let P : ℕ → Prop := fun n => ∃ u v : ℤ, 0 < elliptic71Form a b c u v ∧
    (elliptic71Form a b c u v).toNat = n
  have hex : ∃ n, P n := ⟨_, 1, 0, by simpa [elliptic71Form] using hc, rfl⟩
  obtain ⟨x, y, hp, he⟩ := Nat.find_spec hex
  refine ⟨x, y, hp, fun u v huv => ?_⟩
  have h : Nat.find hex ≤ (elliptic71Form a b c u v).toNat := Nat.find_min' hex ⟨u,v,huv,rfl⟩
  omega

private theorem elliptic71_basis (a b c x y : ℤ)
    (hp : 0 < elliptic71Form a b c x y)
    (hmin : ∀ u v : ℤ, 0 < elliptic71Form a b c u v →
      elliptic71Form a b c x y ≤ elliptic71Form a b c u v) :
    ∃ u v : ℤ, x*v-y*u = 1 := by
  obtain ⟨s, hs⟩ := Int.gcd_dvd_left x y
  obtain ⟨t, ht⟩ := Int.gcd_dvd_right x y
  have he : elliptic71Form a b c x y =
      (↑(Int.gcd x y) : ℤ)^2 * elliptic71Form a b c s t := by
    refine (congrArg₂ (elliptic71Form a b c) hs ht).trans ?_
    unfold elliptic71Form
    ring
  have hst : 0 < elliptic71Form a b c s t := by
    by_contra! hn
    exact (not_le_of_gt hp) (he.le.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))
  have hg : (↑(Int.gcd x y) : ℤ) = 1 := by
    have hle : (↑(Int.gcd x y) : ℤ)^2 ≤ 1 := by
      apply le_of_mul_le_mul_right _ hst
      rw [← he, one_mul]
      exact hmin s t hst
    have hn : (↑(Int.gcd x y) : ℤ) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
      omega
    nlinarith [Int.ofNat_nonneg (Int.gcd x y), show 1 ≤ (↑(Int.gcd x y) : ℤ) by omega]
  refine ⟨-Int.gcdB x y, Int.gcdA x y, ?_⟩
  rw [mul_neg, sub_neg_eq_add, ← Int.gcd_eq_gcd_ab]
  exact hg

private theorem elliptic71_shift (m d : ℤ) (hm : 0 < m) :
    ∃ k : ℤ, -(m : ℤ) ≤ 2*(d+k*m) ∧ 2*(d+k*m) ≤ m := by
  have h := Int.emod_add_mul_ediv d m
  rw [mul_comm m] at h
  have hl := Int.emod_nonneg d (ne_of_gt hm)
  have hu := Int.emod_lt_of_pos d hm
  by_cases he : 2*(d%m) ≤ m
  · refine ⟨-(d/m), ?_⟩
    rw [neg_mul]
    omega
  · refine ⟨-(d/m)-1, ?_⟩
    rw [sub_mul, neg_mul, one_mul]
    omega

theorem elliptic71_reduce (a b c : ℤ) (hc : 0 < c) (hd : -a^2-b*c = 1) :
    ∃ x y : ℤ, c*x^2-2*a*x*y-b*y^2 = 1 := by
  obtain ⟨x,y,hp,hmin⟩ := elliptic71_minimum a b c hc
  obtain ⟨u,v,huv⟩ := elliptic71_basis a b c x y hp hmin
  let m := elliptic71Form a b c x y
  let d := c*x*u-a*(x*v+y*u)-b*y*v
  obtain ⟨k,hl,hr⟩ := elliptic71_shift m d hp
  let n := elliptic71Form a b c (u+k*x) (v+k*y)
  have hdet : m*n-(d+k*m)^2 = 1 := by
    calc
      _ = (-a^2-b*c)*(x*v-y*u)^2 := by
        unfold m n d elliptic71Form
        ring
      _ = 1 := by rw [hd, huv]; norm_num
  change 0 < m at hp
  have hn : 0 < n := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h, sq_nonneg (d+k*m)]
  have hmn : m ≤ n := hmin _ _ hn
  refine ⟨x, y, ?_⟩
  change m = 1
  by_contra h
  have hm : 2 ≤ m := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hmn hp.le, mul_le_mul_of_nonneg_left hm hp.le]

end Q494

