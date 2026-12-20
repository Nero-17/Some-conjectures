import Q494.Newton

namespace Q494.Eta
open Filter Topology

noncomputable section

def horner4 (a b c d e x : ℂ) := (((a*x+b)*x+c)*x+d)*x+e

variable {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℂ}

theorem peel_pole (hx : Tendsto (fun i => (x i)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ i in l, x i ≠ 0) (f : ι → ℂ) (c : ℂ)
    (h : Tendsto (fun i => f i * x i + c) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have he := (h.sub_const c).mul hx
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [hn] with i hi
  change (f i * x i + c - c) * (x i)⁻¹ = f i
  rw [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hi, mul_one]

theorem quartic_pole_zero (hx : Tendsto (fun i => (x i)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ i in l, x i ≠ 0) (a b c d e : ℂ)
    (h : Tendsto (fun i => horner4 a b c d e (x i)) l (𝓝 0)) :
    ∀ z, horner4 a b c d e z = 0 := by
  unfold horner4 at *
  have h3 := peel_pole hx hn (fun i => ((a*x i+b)*x i+c)*x i+d) e h
  have h2 := peel_pole hx hn (fun i => (a*x i+b)*x i+c) d h3
  have h1 := peel_pole hx hn (fun i => a*x i+b) c h2
  have h0 := peel_pole hx hn (fun _ => a) b h1
  have ha : a = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  simp only [ha, zero_mul, zero_add] at h1 h2 h3 h ⊢
  have hb : b = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  simp only [hb, zero_mul, zero_add] at h2 h3 h ⊢
  have hc : c = 0 := tendsto_nhds_unique tendsto_const_nhds h2
  simp only [hc, zero_mul, zero_add] at h3 h ⊢
  have hd : d = 0 := tendsto_nhds_unique tendsto_const_nhds h3
  simp only [hd, zero_mul, zero_add] at h ⊢
  exact fun _ => tendsto_nhds_unique tendsto_const_nhds h

theorem phi_of_cusp {M : Type*} (X A B C D : M → ℂ) (τ : ι → M)
    (hx : Tendsto (fun i => (X (τ i))⁻¹) l (𝓝 0))
    (hn : ∀ᶠ i in l, X (τ i) ≠ 0)
    (poly : ∀ y : ℂ, ∃ a b c d e : ℂ, ∀ z,
      (y-A z)*(y-B z)*(y-C z)*(y-D z) = horner4 a b c d e (X z))
    (jet : ∀ y : ℂ, Tendsto (fun i => (y-A (τ i))*(y-B (τ i))*(y-C (τ i))*(y-D (τ i))
      - Newton.phi (X (τ i)) y) l (𝓝 0)) (z : M) (y : ℂ) :
    (y-A z)*(y-B z)*(y-C z)*(y-D z) = Newton.phi (X z) y := by
  obtain ⟨a,b,c,d,e,he⟩ := poly y
  have diff (w : M) :
      (y-A w)*(y-B w)*(y-C w)*(y-D w) - Newton.phi (X w) y =
        horner4 (a-1) (b-Newton.cubicCoeff y) (c-Newton.quadraticCoeff y)
          (d-Newton.linearCoeff y) (e-(y-12)^4) (X w) := by
    rw [he]
    unfold horner4 Newton.phi Newton.cubicCoeff Newton.quadraticCoeff Newton.linearCoeff
    ring
  apply sub_eq_zero.mp
  rw [diff]
  apply quartic_pole_zero (x := fun i => X (τ i)) hx hn
  exact (jet y).congr' (Eventually.of_forall fun i => diff (τ i))

end
end Q494.Eta
