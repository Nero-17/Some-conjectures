import BetaReflected
import BetaGoodHeights
import Paper

open Set Metric
namespace FujiiPaper

/-- A three-radius estimate for the complete logarithmic derivative. The
outer circle controls both the analytic remainder and the zero count. -/
theorem beta_three_radius_bound (c z : ℂ) {t r R M d : ℝ}
    (ht : 0 ≤ t) (htr : t < r) (hrR : r < R) (hd : 0 < d)
    (hc : dirichletBeta c ≠ 0) (hz : dist z c ≤ t) (hβ : dirichletBeta z ≠ 0)
    (hM : ∀ w : ℂ, ‖w-c‖ ≤ R → ‖dirichletBeta w‖ ≤ M)
    (hsep : ∀ a : ℂ, ‖a-c‖ ≤ r → dirichletBeta a = 0 → d ≤ ‖z-a‖) :
    ‖logDeriv dirichletBeta z‖ ≤ (2*((r+t)/(r-t))/(r-t) +
      (1/(r-t)+1/d)/(-Real.log (r/R))) *
      (Real.log (M+1)-Real.log ‖dirichletBeta c‖) := by
  have hr := ht.trans_lt htr
  have hR := hr.trans hrR
  have hMc := hM c (by simpa using hR.le)
  have hMp := (norm_pos_iff.mpr hc).trans_le hMc
  have hq : 0 < -Real.log (r/R) := neg_pos.mpr (Real.log_neg (div_pos hr hR) ((div_lt_one hR).mpr hrR))
  obtain ⟨S,hS,hrem⟩ := beta_disk_partial_fractions c ht htr hc
    (fun w hw => hM w (hw.le.trans hrR.le))
  have hcnt := beta_disk_count_bound S c hR (div_pos hr hR) ((div_lt_one hR).mpr hrR)
    hc (fun a ha => by rw [div_mul_cancel₀ _ hR.ne']; exact ((hS a).mp ha).1)
    (fun w hw => hM w hw.le)
  push_cast at hcnt
  let N := ∑ a ∈ S, (betaMultiplicity a : ℝ)
  let L := Real.log (M+1)-Real.log ‖dirichletBeta c‖
  have hN : N ≤ L / (-Real.log (r/R)) := by
    apply (le_div_iff₀ hq).mpr
    exact hcnt.trans (sub_le_sub_right (Real.log_le_log hMp (le_add_of_nonneg_right zero_le_one)) _)
  let p := ∑ a ∈ S, (betaMultiplicity a : ℂ)/(z-a)
  have hp : ‖p‖ ≤ N/d := by
    apply (norm_sum_le _ _).trans
    rw [show N/d = ∑ a ∈ S, (betaMultiplicity a : ℝ)/d from Finset.sum_div ..]
    apply Finset.sum_le_sum
    intro a ha
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd
      (hsep a ((hS a).mp ha).1 ((hS a).mp ha).2)
  have h := norm_add_le (logDeriv dirichletBeta z-p) p
  rw [sub_add_cancel] at h
  apply h.trans
  apply (add_le_add (hrem z hz hβ) hp).trans
  change 2*((r+t)/(r-t))*L/(r-t) + N/(r-t) + N/d ≤ _
  calc
    _ ≤ 2*((r+t)/(r-t))*L/(r-t) + (L/(-Real.log (r/R)))/(r-t) +
        (L/(-Real.log (r/R)))/d := by gcongr; linarith
    _ = _ := by dsimp only [L]; ring

/-- The constants are fixed throughout the strip, including at arbitrarily large heights. -/
theorem beta_strip_separated :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 1 ≤ K ∧ ∀ (s : ℂ) (d : ℝ),
      1/4 ≤ s.re → s.re ≤ 2 → 0 < d →
      (∀ a : ℂ, 0 < a.re → dirichletBeta a = 0 → d ≤ ‖s-a‖) →
      ‖logDeriv dirichletBeta s‖ ≤ (A+B/d)*Real.log (K*(2+|s.im|)) := by
  obtain ⟨b,hb,hbnd⟩ := beta_uniform_right_half_plane
  let σ := b+4
  have hσ : 6 ≤ σ := by dsimp [σ]; linarith
  let t := σ-1/4
  let r := σ-1/8
  let R := σ-1/16
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t,r]; linarith
  have hrR : r < R := by dsimp [r,R]; linarith
  have hR := (ht.trans_lt htr).trans hrR
  have hq := neg_pos.mpr (Real.log_neg (div_pos (ht.trans_lt htr) hR) ((div_lt_one hR).mpr hrR))
  have hgap := sub_pos.mpr htr
  have hsum : 0 < r+t := by linarith
  refine ⟨2*((r+t)/(r-t))/(r-t)+(1/(r-t))/(-Real.log (r/R)),1/(-Real.log (r/R)),
    64*σ,by positivity,by positivity,by linarith,fun s d hs hs' hd hsep => ?_⟩
  let c : ℂ := ⟨σ,s.im⟩
  have hcenter := (hbnd c (by change b ≤ b+4; linarith)).1
  have hc : dirichletBeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnon : dirichletBeta s ≠ 0 := by
    intro h
    have := hsep s (by linarith) h
    simp at this
    linarith
  have hre (w : ℂ) (hw : ‖w-c‖ ≤ R) : 1/16 ≤ w.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (w-c))).1
    change -‖w-c‖ ≤ w.re-σ at h
    have hh := (neg_le_neg hw).trans h
    change -(σ-1/16) ≤ w.re-σ at hh
    linarith only [hh]
  have hz : dist s c ≤ t := by
    have he : s-c = ((s.re-σ : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    dsimp [t]; linarith
  let M := 16*(2*σ+|s.im|)
  have hM : ∀ w : ℂ, ‖w-c‖ ≤ R → ‖dirichletBeta w‖ ≤ M := by
    intro w hw
    have hx := hre w hw
    have hn := norm_add_le (w-c) c
    rw [sub_add_cancel] at hn
    have hcn := Complex.norm_le_abs_re_add_abs_im c
    change ‖c‖ ≤ |σ|+|s.im| at hcn
    rw [abs_of_nonneg (by linarith)] at hcn
    apply (dirichletBeta_growth (by linarith : 0 < w.re)).trans
    rw [div_le_iff₀ (by linarith)]
    have hMp : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg s.im]
    have hm := mul_le_mul_of_nonneg_left hx hMp
    dsimp [M] at hm ⊢
    have hh := hn.trans (add_le_add hw hcn)
    change ‖w‖ ≤ (σ-1/16)+(σ+|s.im|) at hh
    apply le_trans hh
    apply le_trans _ hm
    linarith only
  have h := beta_three_radius_bound c s ht htr hrR hd hc hz hnon hM
    (fun a ha ha' => hsep a (by have := hre a (ha.trans hrR.le); linarith) ha')
  apply h.trans
  have hfac : 2*((r+t)/(r-t))/(r-t)+(1/(r-t)+1/d)/(-Real.log (r/R)) =
      2*((r+t)/(r-t))/(r-t)+(1/(r-t))/(-Real.log (r/R))+(1/(-Real.log (r/R)))/d := by ring
  rw [hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcp := norm_pos_iff.mpr hc
  have hMp : 0 < M+1 := by dsimp [M]; linarith [abs_nonneg s.im]
  rw [← Real.log_div hMp.ne' hcp.ne']
  apply Real.log_le_log (div_pos hMp hcp)
  rw [div_le_iff₀ hcp]
  have hk : 0 ≤ 64*σ*(2+|s.im|) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hcenter hk
  dsimp [M]
  nlinarith [mul_nonneg (show 0 ≤ 32*σ-16 by linarith) (abs_nonneg s.im)]

/-- At the same pair of heights, the full logarithmic derivative satisfies a
quadratic logarithmic bound uniformly along both horizontal segments. -/
theorem beta_horizontal_contours (hRH : BetaCriticalLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ H ∈ Ioo (T-1/2) (T+1/2),
      ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 → (s.im = H ∨ s.im = -H) →
        dirichletBeta s ≠ 0 ∧
        ‖logDeriv dirichletBeta s‖ ≤ C*(1+Real.log (2+|T|))^2 := by
  obtain ⟨A,B,K,hA,hB,hK,hstrip⟩ := beta_strip_separated
  obtain ⟨k,hk,hh⟩ := beta_good_heights
  have hKp : 0 < K := by linarith
  let J := Real.log (2*K)
  have hJ : 0 < J := Real.log_pos (by linarith)
  refine ⟨(A+B/k)*(1+J), by positivity,fun T => ?_⟩
  obtain ⟨H,hH,havoid⟩ := hh T
  refine ⟨H,hH,fun s hs hs' him => ?_⟩
  let L := Real.log (2+|T|)
  have hL : 0 < L := Real.log_pos (by linarith [abs_nonneg T])
  have hsep (a : ℂ) (ha : 0 < a.re) (hz : dirichletBeta a = 0) :
      k/L ≤ ‖s-a‖ := by
    have hu : a.re ≤ 1 := by
      by_contra! h
      let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
      rw [dirichletBeta,ZMod.LFunction_eq_LSeries _ h] at hz
      exact χ.LSeries_ne_zero_of_one_lt_re h hz
    have hl : 1/2 ≤ a.re := by
      rcases lt_or_eq_of_le hu with h|h
      · exact (hRH a ha h hz).ge
      · linarith
    obtain ⟨hp,hm⟩ := havoid a hz hl hu
    apply le_trans _ (Complex.abs_im_le_norm (s-a))
    change k/L ≤ |s.im-a.im|
    rcases him with he|he
    · simpa only [he] using hp
    · rw [he,show -H-a.im = -(H+a.im) by ring,abs_neg]
      exact hm
  have hd := div_pos hk hL
  have hn : dirichletBeta s ≠ 0 := by
    intro h
    have hh := hsep s (by linarith) h
    exact (not_le_of_gt hd) (by simpa using hh)
  refine ⟨hn,(hstrip s _ hs hs' hd hsep).trans ?_⟩
  have hHt : |H-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hH.1],by linarith [hH.2]⟩
  have hmod := abs_add_le (H-T) T
  rw [sub_add_cancel] at hmod
  have he : |s.im| = |H| := by rcases him with he|he <;> simp [he]
  have hx : K*(2+|s.im|) ≤ (2*K)*(2+|T|) := by
    rw [he,show (2*K)*(2+|T|) = K*(2*(2+|T|)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg T]) hKp.le
  have hlog := Real.log_le_log (mul_pos hKp (by linarith [abs_nonneg s.im])) hx
  rw [Real.log_mul (show 2*K ≠ 0 by positivity) (show 2+|T| ≠ 0 by linarith [abs_nonneg T])] at hlog
  change _ ≤ J+L at hlog
  have hfirst : A+B/(k/L) ≤ (A+B/k)*(1+L) := by
    rw [show B/(k/L) = (B/k)*L by field_simp]
    nlinarith [div_pos hB hk,mul_pos hA hL]
  have hsecond : J+L ≤ (1+J)*(1+L) := by nlinarith [mul_pos hJ hL]
  calc
    _ ≤ ((A+B/k)*(1+L))*((1+J)*(1+L)) :=
      (mul_le_mul_of_nonneg_left (hlog.trans hsecond) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hfirst (by positivity))
    _ = _ := by change _ = (A+B/k)*(1+J)*(1+L)^2; ring

end FujiiPaper
