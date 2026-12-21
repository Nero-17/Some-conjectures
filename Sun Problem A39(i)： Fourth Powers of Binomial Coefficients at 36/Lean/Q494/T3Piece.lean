import Q494.A39H3Full
namespace A202750
open AddMonoidAlgebra
variable {R : Type*} [CommRing R]
noncomputable def t3inv (r : L R) (ci : R) (v : V) (K KR : ℤ) (n : ℕ) : L R :=
  single (-v) ci * ∑ k ∈ Finset.range (((n : ℤ) * K + K + KR).toNat + 1), (-(single 0 ci * r)) ^ k

set_option maxHeartbeats 1600000 in
theorem t3piece (φ : V →+ ℤ) (Q G H h r R1 R2 R3 : L R) (c ci : R) (v : V) (K KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single v 1 * (single 0 c + r)) (hv : 0 ≤ φ v) (hc : c * ci = 1)
    (hr : WtB φ (-1) r) (hQ : WtB φ K Q) (hG : WtB φ K G) (hH : WtB φ K H)
    (hR1 : WtB φ KR R1) (hR2 : WtB φ KR R2) (hR3 : WtB φ KR R3) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (n : ℕ) :
    let g := t3inv r ci v K KR n
    ∀ k : ℕ, k ≤ n → ct (Q ^ k * H) =
      ct (Q ^ k * (G * th px (R1 * g) - th px G * (R1 * g))) +
      ct (Q ^ k * (G * th py (R2 * g) - th py G * (R2 * g))) +
      ct (Q ^ k * (G * th pz (R3 * g) - th pz G * (R3 * g))) := by
  set e : L R := -(single 0 ci * r) with he
  set M : ℕ := ((n : ℤ) * K + K + KR).toNat + 1 with hM
  have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (Int.natCast_nonneg n) hK
  have hMz : (M : ℤ) = (n : ℤ) * K + K + KR + 1 := by
    have h0 : 0 ≤ (n : ℤ) * K + K + KR := by linarith
    rw [hM]; push_cast; rw [Int.toNat_of_nonneg h0]
  have hn1 : ((n + 1 : ℕ) : ℤ) * K = (n : ℤ) * K + K := by push_cast; ring
  set E : L R := e ^ M with hEdef
  set S : L R := ∑ k ∈ Finset.range M, e ^ k with hS
  set g : L R := single (-v) ci * S with hg
  -- the truncated inverse
  have hhg : h * g = 1 - E := by
    have h1 : single v (1 : R) * single (-v) ci = single 0 ci := by
      rw [single_mul_single, one_mul, add_neg_cancel]
    have h2 : (single 0 c + r) * single 0 ci = 1 - e := by
      rw [he, add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
    have h3 : (1 - e) * S = 1 - E := mul_neg_geom_sum e M
    rw [hh, hg]
    linear_combination ((single 0 c + r) * S) * h1 + S * h2 + h3
  -- weights
  have he_w : WtB φ (-1) e := by
    have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
    rw [he]
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB φ 0 (e ^ k) := fun k => (he_w.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have hg_w : WtB φ 0 g := by
    have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
    have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => e ^ k) (fun k _ => hpow k)
    refine (h1.mul h2).mono ?_
    rw [map_neg]; linarith
  have hE_w : WtB φ (-(M : ℤ)) E := (he_w.pow M).mono (by linarith)
  have hGn : ∀ k : ℕ, WtB φ (k * K) (G ^ k) := fun k => hG.pow k
  -- the identity, summed
  have hthE : ∀ δ : V →+ ℤ, th δ (h * g) = - th δ E := by
    intro δ
    rw [hhg, map_sub]
    have : th δ (1 : L R) = 0 := by rw [one_def, th_single]; simp
    rw [this, zero_sub]
  change ∀ k : ℕ, k ≤ n → ct (Q ^ k * H) =
      ct (Q ^ k * (G * th px (R1 * g) - th px G * (R1 * g))) +
      ct (Q ^ k * (G * th py (R2 * g) - th py G * (R2 * g))) +
      ct (Q ^ k * (G * th pz (R3 * g) - th pz G * (R3 * g)))
  intro k hk
  have hkQ : WtB φ ((n : ℤ) * K) (Q ^ k) :=
    (hQ.pow k).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hK)
  have kill : ∀ F : L R, WtB φ (K + KR) F → ∀ D : L R, WtB φ (-(M : ℤ)) D →
      ct (Q ^ k * F * D) = 0 := by
    intro F hf D hd
    rw [ct_apply]
    exact ct_eq_zero ((hkQ.mul hf).mul hd) (by rw [hMz]; linarith)
  have aux (δ : V →+ ℤ) (A : L R) (ha : WtB φ KR A) :
      ct (Q ^ k * ((G * h * th δ A - A * th δ (G * h)) * g ^ 2)) =
      ct (Q ^ k * (G * th δ (A * g) - th δ G * (A * g))) := by
    have hw : WtB φ KR (A * g) := (ha.mul hg_w).mono (by simp)
    have ee := hthE δ
    rw [th_mul] at ee
    have eq : Q ^ k * ((G * h * th δ A - A * th δ (G * h)) * g ^ 2) =
        Q ^ k * (G * th δ (A * g) - th δ G * (A * g)) -
        Q ^ k * (G * th δ (A * g) - th δ G * (A * g)) * E +
        Q ^ k * (G * (A * g)) * th δ E := by
      rw [th_mul δ G h, th_mul δ A g]
      linear_combination (Q ^ k * (G * (th δ A * g + A * th δ g) - th δ G * (A * g))) * hhg -
        (Q ^ k * G * A * g) * ee
    rw [eq, map_add, map_sub, kill _ ((hG.mul (hw.th δ)).sub ((hG.th δ).mul hw)) _ hE_w,
      kill _ (hG.mul hw) _ (hE_w.th δ), sub_zero, add_zero]
  have hwH := hH.mono (show K ≤ K + KR by linarith)
  have hwE : WtB φ 0 E := hE_w.mono (by linarith)
  have lhs : ct (Q ^ k * (H * h ^ 2 * g ^ 2)) = ct (Q ^ k * H) := by
    have eq : Q ^ k * (H * h ^ 2 * g ^ 2) =
        Q ^ k * H - Q ^ k * H * E - Q ^ k * H * (E * (1 - E)) := by
      rw [mul_assoc H, ← mul_pow, hhg]
      ring
    have hw : WtB φ (-(M : ℤ)) (E * (1 - E)) :=
      (hE_w.mul ((WtB.one (φ := φ)).sub hwE)).mono (by simp)
    rw [eq, map_sub, map_sub, kill _ hwH _ hE_w, kill _ hwH _ hw, sub_zero, sub_zero]
  rw [← lhs, hid, add_mul, add_mul, mul_add, mul_add, map_add, map_add,
    aux px R1 hR1, aux py R2 hR2, aux pz R3 hR3]
end A202750

