import BetaReal

open Set Filter
open scoped Topology

namespace FujiiPaper

/-- Every compact contour window contains only finitely many distinct beta zeros. -/
theorem beta_zeros_finite_on_compact {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | dirichletBeta z = 0}.Finite := by
  by_contra hinf
  obtain ⟨z, _, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    (show {w ∈ K | dirichletBeta w = 0} ⊆ K from fun _ hw => hw.1)
  have hf : ∃ᶠ w in 𝓝[≠] z, dirichletBeta w = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hz).mono (fun _ hw => ⟨hw.2.2, hw.1⟩)
  exact dirichletBeta_order_finite z (analyticOrderAt_eq_top.mpr
    ((dirichletBeta_entire z).frequently_zero_iff_eventually_zero.mp hf))

/-- The Mellin contour may carry any weight holomorphic at the translated zero. -/
theorem beta_contour_coefficient {M : ℂ → ℂ} (ρ u : ℂ)
    (hM : ContinuousAt M (ρ-u)) :
    Tendsto (fun z : ℂ => (z-(ρ-u)) * (M z *
      (-deriv dirichletBeta (z+u) / dirichletBeta (z+u)))) (𝓝[≠] (ρ-u))
      (𝓝 (-(betaMultiplicity ρ : ℂ) * M (ρ-u))) := by
  have h := (shifted_beta_pole_limit ρ u).mul
    (hM.continuousWithinAt.tendsto (s := ({ρ-u}ᶜ)))
  convert h using 1
  funext z
  ring

/-- Both horizontal sides avoid all beta zeros in a prescribed compact window;
real translations of the contour leave the ordinate unchanged. -/
theorem beta_exists_regular_height {K : Set ℂ} (hK : IsCompact K)
    {lo hi : ℝ} (hlt : lo < hi) :
    ∃ T ∈ Ioo lo hi, ∀ z ∈ K, (z.im = T ∨ z.im = -T) → dirichletBeta z ≠ 0 := by
  let zeros := {z ∈ K | dirichletBeta z = 0}
  have hf : zeros.Finite := beta_zeros_finite_on_compact hK
  have hb := (hf.image Complex.im).union (hf.image (fun z => -z.im))
  have hn : ¬ Ioo lo hi ⊆ (Complex.im '' zeros ∪ (fun z : ℂ => -z.im) '' zeros) :=
    fun hsub => Set.Ioo_infinite hlt (hb.subset hsub)
  obtain ⟨T, hT, hout⟩ := Set.not_subset.mp hn
  refine ⟨T, hT, ?_⟩
  intro z hz hor he
  apply hout
  rcases hor with hp | hn
  · exact Or.inl ⟨z, ⟨hz, he⟩, hp⟩
  · exact Or.inr ⟨z, ⟨hz, he⟩, by simpa [hn]⟩

/-- A height with explicit clearance from a finite set of forbidden ordinates. -/
theorem exists_height_separated (B : Finset ℝ) {lo hi : ℝ} (hlt : lo < hi) :
    ∃ T ∈ Ioo lo hi, ∀ b ∈ B, (hi-lo) / (2*((B.card:ℝ)+2)) ≤ |T-b| := by
  classical
  let d := (hi-lo) / ((B.card:ℝ)+2)
  have hd : 0 < d := div_pos (sub_pos.mpr hlt) (by positivity)
  have hlen : ((B.card:ℝ)+2)*d = hi-lo := by
    dsimp [d]
    field_simp
  let t := fun i : Fin (B.card+1) => lo + ((i.val:ℝ)+1)*d
  have ht (i : Fin (B.card+1)) : t i ∈ Ioo lo hi := by
    have hh : i.val ≤ B.card := by omega
    have hk : (i.val:ℝ) ≤ B.card := by exact_mod_cast hh
    constructor
    · dsimp [t]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hd.le]
    · dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right hk hd.le]
  have hr : (hi-lo)/(2*((B.card:ℝ)+2)) = d/2 := by dsimp [d]; rw [div_div, mul_comm ((B.card:ℝ)+2)]
  rw [hr]
  apply Classical.byContradiction
  intro hn
  push_neg at hn
  choose b hb hdist using fun i => hn (t i) (ht i)
  let f : Fin (B.card+1) → ↥B := fun i => ⟨b i, hb i⟩
  have horder (i j : Fin (B.card+1)) (hij : i < j) : f i ≠ f j := by
    intro he
    have heq : b i = b j := congrArg Subtype.val he
    have h₁ := (abs_lt.mp (hdist i)).1
    have h₂ := (abs_lt.mp (hdist j)).2
    have hstep : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    dsimp only [t] at h₁ h₂
    rw [heq] at h₁
    nlinarith [mul_le_mul_of_nonneg_right hstep hd.le]
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (horder i j h he)
    · exact h
    · exact False.elim (horder j i h he.symm)
  simpa using Fintype.card_le_of_injective f hinj

/-- In a positive height window the absolute ordinates simultaneously control
the upper and lower horizontal sides. -/
theorem beta_height_separation {K : Set ℂ} (hK : IsCompact K) {lo hi : ℝ}
    (hlt : lo < hi) :
    ∃ T ∈ Ioo lo hi, ∀ z ∈ K, dirichletBeta z = 0 →
      (hi-lo) / (2*(({w ∈ K | dirichletBeta w = 0}.ncard:ℝ)+2)) ≤ abs (T - abs z.im) := by
  classical
  let zeros := {w ∈ K | dirichletBeta w = 0}
  have hf : zeros.Finite := beta_zeros_finite_on_compact hK
  let ordinates := hf.toFinset.image (fun z : ℂ => |z.im|)
  obtain ⟨T, hT, hgap⟩ := exists_height_separated ordinates hlt
  refine ⟨T, hT, fun z hz he => ?_⟩
  have hm : z ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hz, he⟩
  apply le_trans _ (hgap _ (Finset.mem_image_of_mem _ hm))
  have hc : ordinates.card ≤ zeros.ncard := by
    simpa only [Set.ncard_eq_toFinset_card zeros hf] using
      (Finset.card_image_le (s := hf.toFinset) (f := fun z : ℂ => |z.im|))
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) (by positivity)
  change 2*((ordinates.card:ℝ)+2) ≤ 2*((zeros.ncard:ℝ)+2)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast hc) _) (by norm_num)

end FujiiPaper
