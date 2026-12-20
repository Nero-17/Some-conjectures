import Q494.SunEta

namespace Q494.Modular
open Q494.Eta Filter Topology

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

/-- Local-parameter interpretation of the two simple orders. The same
chart is used for all functions at a given cusp. -/
def Coord71OrderLaws (ord : (ℂ → ℂ) → ℕ → ℕ → ℚ) : Prop :=
  ∀ d : ℕ, (d = 10 ∨ d = 1 ∨ d = 2 ∨ d = 5) →
    ∃ τ : ℂ → ℂ, ∀ f : ℂ → ℂ,
      (ord f 1 d = -1 ↔ ∃ a : ℂ, a ≠ 0 ∧
        Tendsto (fun q => q * f (τ q)) (𝓝[≠] 0) (𝓝 a)) ∧
      (ord f 1 d = 1 ↔ ∃ a : ℂ, a ≠ 0 ∧
        Tendsto (fun q => f (τ q) / q) (𝓝[≠] 0) (𝓝 a))

theorem coord71_local_orders (τ : ℂ → ℂ)
    (hu : (∃ a : ℂ, a ≠ 0 ∧
        Tendsto (fun q => q * sunU (τ q)) (𝓝[≠] 0) (𝓝 a)) ∨
      (∃ a : ℂ, a ≠ 0 ∧
        Tendsto (fun q => sunU (τ q) / q) (𝓝[≠] 0) (𝓝 a))) :
    ∃ b : ℂ, b ≠ 0 ∧ Tendsto (fun q => q * actualX (τ q)) (𝓝[≠] 0) (𝓝 b) ∧
      Tendsto (fun q => sunT sunU (τ q) / q) (𝓝[≠] 0) (𝓝 b⁻¹) := by
  have hq : Tendsto (fun q : ℂ => q) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : ∀ᶠ q : ℂ in 𝓝[≠] 0, q ≠ 0 := self_mem_nhdsWithin
  suffices ∃ b : ℂ, b ≠ 0 ∧ Tendsto (fun q => q * actualX (τ q)) (𝓝[≠] 0) (𝓝 b) by
    obtain ⟨b, hb, hx⟩ := this
    refine ⟨b, hb, hx, (hx.inv₀ hb).congr' ?_⟩
    filter_upwards [hn] with q _
    change (q * actualX (τ q))⁻¹ = 1 / actualX (τ q) / q
    rw [one_div, div_eq_mul_inv, mul_inv_rev]
  rcases hu with ⟨a, ha, hu⟩ | ⟨a, ha, hu⟩
  · refine ⟨a, ha, ?_⟩
    have h := (hu.add (hq.mul_const 6)).add (((hq.pow 2).mul_const 25).div hu ha)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, add_zero] at h
    apply h.congr'
    filter_upwards [hn] with q hq'
    change q * sunU (τ q) + q * 6 + q ^ 2 * 25 / (q * sunU (τ q)) =
      q * (sunU (τ q) + 6 + 25 / sunU (τ q))
    rw [show q ^ 2 * 25 = q * (q * 25) by ring, mul_div_mul_left _ _ hq']
    simp only [div_eq_mul_inv]
    ring
  · refine ⟨25 / a, div_ne_zero (by norm_num) ha, ?_⟩
    have hc : Tendsto (fun _ : ℂ => (25 : ℂ)) (𝓝[≠] 0) (𝓝 25) := tendsto_const_nhds
    have h := (((hq.pow 2).mul hu).add (hq.mul_const 6)).add (hc.div hu ha)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h
    apply h.congr'
    filter_upwards [hn] with q hq'
    change q ^ 2 * (sunU (τ q) / q) + q * 6 + 25 / (sunU (τ q) / q) =
      q * (sunU (τ q) + 6 + 25 / sunU (τ q))
    rw [div_div_eq_mul_div, pow_two, mul_assoc q q,
      mul_comm q (sunU (τ q) / q), div_mul_cancel₀ _ hq']
    simp only [div_eq_mul_inv]
    ring

theorem coord71_orders (h : RouseWebb ModularForm.eta ord)
    (laws : Coord71OrderLaws ord) (d : ℕ) (hd : d = 10 ∨ d = 1 ∨ d = 2 ∨ d = 5) :
    ord actualX 1 d = -1 ∧ ord (sunT sunU) 1 d = 1 := by
  obtain ⟨τ, ht⟩ := laws d hd
  have hu : ord sunU 1 d = -1 ∨ ord sunU 1 d = 1 := by
    have ho := (modular_units h).2.2.2
    simp only [Prod.mk.injEq] at ho
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inl ho.1
    · exact Or.inr ho.2.1
    · exact Or.inr ho.2.2.1
    · exact Or.inl ho.2.2.2
  obtain ⟨b, hb, hx, ht'⟩ := coord71_local_orders τ
    (hu.imp (ht sunU).1.mp (ht sunU).2.mp)
  exact ⟨(ht actualX).1.mpr ⟨b, hb, hx⟩, (ht (sunT sunU)).2.mpr ⟨_, inv_ne_zero hb, ht'⟩⟩

end Q494.Modular
