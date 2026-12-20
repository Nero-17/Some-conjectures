import Q494.T3Piece
namespace A202750
open AddMonoidAlgebra

theorem t3cert_R {R : Type*} [CommRing R] (lQ lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hQw : lQ.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (ci Di : R) (hc : (c : R) * ci = 1) (hD : (cD : R) * Di = 1) (n : ℕ) :
    let g := t3inv (toL lr) ci v K KR n
    let A := single 0 Di * toL lR1 * g
    let B := single 0 Di * toL lR2 * g
    let C := single 0 Di * toL lR3 * g
    ∀ k : ℕ, k ≤ n → ct ((toL lQ : L R) ^ k * toL lH) =
      ct ((toL lQ : L R) ^ k * (toL lG * th px A - th px (toL lG) * A)) +
      ct ((toL lQ : L R) ^ k * (toL lG * th py B - th py (toL lG) * B)) +
      ct ((toL lQ : L R) ^ k * (toL lG * th pz C - th pz (toL lG) * C)) := by
  simp only [Bool.and_eq_true] at hRw
  obtain ⟨⟨r1, r2⟩, r3⟩ := hRw
  have hm := congrArg (mapRingHom V (Int.castRingHom R)) hid
  simp only [map_add, map_sub, map_mul, map_pow, map_th, map_toL, mapRingHom_single, eq_intCast] at hm
  have hDi : single (0 : V) Di * single 0 (cD : R) = 1 := by
    rw [single_mul_single, add_zero, mul_comm, hD, one_def]
  have ths : ∀ (φ : V →+ ℤ) (f : L R), th φ (single 0 Di * f) = single 0 Di * th φ f :=
    fun φ f => th_smul_int φ Di f
  have sR : ∀ l : List (V × ℤ), l.all (fun t => decide (wtf w t.1 ≤ KR)) = true →
      WtB (wt w) KR (single 0 Di * toL l : L R) :=
    fun l hl => ((WtB.single (φ := wt w) (A := 0) 0 Di (by simp)).mul (WtB.of_all w l KR hl)).mono
      (by simp)
  refine t3piece (wt w) (toL lQ) (toL lG) (toL lH) (toL lh) (toL lr) (single 0 Di * toL lR1) (single 0 Di * toL lR2)
    (single 0 Di * toL lR3) (c : R) ci v K KR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n
  · rw [ths, ths, ths]
    linear_combination (single (0 : V) Di) * hm - (toL lH * toL lh ^ 2) * hDi
  · rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
    simp
    rfl
  · rw [wt_apply]; exact hv
  · exact hc
  · exact WtB.of_all w lr (-1) hrw
  · exact WtB.of_all w lQ K hQw
  · exact WtB.of_all w lG K hGw
  · exact WtB.of_all w lH K hHw
  · exact sR lR1 r1
  · exact sR lR2 r2
  · exact sR lR3 r3
  · exact hK
  · exact hKR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem t3spec (n : ℕ) :
    let Q := (toL (lL 36) : L ℚ)
    let g := t3inv (toL lr_x36) (-1/432 : ℚ) (4,0,0) 1 5 n
    let A := single 0 (1/729 : ℚ) * toL lR1_x36 * g
    let B := single 0 (1/729 : ℚ) * toL lR2_x36 * g
    let C := single 0 (1/729 : ℚ) * toL lR3_x36 * g
    ∀ k : ℕ, k ≤ n → ct (Q ^ k * (-Q - 7)) =
      ct (Q ^ k * ((Q - 1) * th px A - th px (Q - 1) * A)) +
      ct (Q ^ k * ((Q - 1) * th py B - th py (Q - 1) * B)) +
      ct (Q ^ k * ((Q - 1) * th pz C - th pz (Q - 1) * C)) := by
  have hG : (toL (lG 36) : L ℚ) = toL (lL 36) - 1 := by
    have h := congrArg (mapRingHom V (Int.castRingHom ℚ)) (G_eq 36)
    simp only [map_add, map_one, map_toL] at h
    exact eq_sub_of_add_eq h
  have hH : (toL (lH 36 8 7) : L ℚ) = -toL (lL 36) - 7 := by
    have h := congrArg (mapRingHom V (Int.castRingHom ℚ)) (H_eq 36 8 7)
    simp only [map_add, map_mul, map_intCast, map_toL] at h
    rw [h, hG]
    push_cast
    ring
  have h := t3cert_R (R := ℚ) (lL 36) (lG 36) (lH 36 8 7) cD_x36 (-432)
    (4,0,0) (1,-1,0) 1 5 lh_x36 lr_x36 lR1_x36 lR2_x36 lR3_x36
    identZ_x36 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (-1/432) (1/729) (by norm_num) (by norm_num [cD_x36]) n
  rw [hH, hG] at h
  exact h

end A202750
