import Q494.EtaQExpansion
import Q494.EtaCMJoin
import Q494.EtaTail

namespace Q494.Eta
open Function Filter Topology
noncomputable section

def scaledX (q : ℂ) : ℂ :=
  let a := etaEuler q 1 * etaEuler q 2
  let b := etaEuler q 5 * etaEuler q 10
  (a/b)^2 + 6*q + 25*q^2*(b/a)^2

private theorem euler_origin {m : ℕ} (hm : 0 < m) : etaEuler 0 m = 1 := by
  unfold etaEuler
  have h : ∀ i : ℕ, (0 : ℂ) ^ (m * (i + 1)) = 0 :=
    fun i => zero_pow (Nat.mul_pos hm (Nat.succ_pos i)).ne'
  simp [h]

theorem scaledX_zero : scaledX 0 = 1 := by
  simp [scaledX, euler_origin (m := 1) (by decide), euler_origin (m := 2) (by decide),
    euler_origin (m := 5) (by decide), euler_origin (m := 10) (by decide)]

private theorem pair_origin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ContinuousAt (fun q => etaEuler q m * etaEuler q n) 0 ∧
      etaEuler 0 m * etaEuler 0 n ≠ 0 :=
  ⟨(etaEuler_continuousAt_zero hm).mul (etaEuler_continuousAt_zero hn),
   by simp [euler_origin hm, euler_origin hn]⟩

theorem scaledX_cont : ContinuousAt scaledX 0 := by
  obtain ⟨ha, ha0⟩ := pair_origin (m := 1) (n := 2) (by decide) (by decide)
  obtain ⟨hb, hb0⟩ := pair_origin (m := 5) (n := 10) (by decide) (by decide)
  have hid : ContinuousAt (fun q : ℂ => q) 0 := continuousAt_id
  exact (((ha.div hb hb0).pow 2).add (continuousAt_const.mul hid)).add
    ((continuousAt_const.mul (hid.pow 2)).mul ((hb.div ha ha0).pow 2))

theorem scaledX_eq (τ : ℂ) (ht : 0 < τ.im) :
    scaledX (Periodic.qParam 1 τ) = Periodic.qParam 1 τ * actualX τ := by
  have hq : Periodic.qParam 1 τ ≠ 0 := Complex.exp_ne_zero _
  unfold actualX scaledX
  rw [eta_u_product]
  dsimp only
  rw [div_eq_mul_inv (25 : ℂ), mul_inv_rev, inv_inv, ← inv_pow, inv_div]
  field_simp

private theorem scaledX_clear_pair (q a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a/b)^2 + 6*q + 25*q^2*(b/a)^2) * (a^2*b^2) =
      (a^2)^2 + 6*q*(a^2*b^2) + 25*q^2*(b^2)^2 := by
  field_simp <;> ring

theorem scaledX_clear : ∀ᶠ q : ℂ in 𝓝 0,
    let a := etaEuler q 1 * etaEuler q 2
    let b := etaEuler q 5 * etaEuler q 10
    scaledX q * (a^2*b^2) = (a^2)^2 + 6*q*(a^2*b^2) + 25*q^2*(b^2)^2 := by
  obtain ⟨ha, ha0⟩ := pair_origin (m := 1) (n := 2) (by decide) (by decide)
  obtain ⟨hb, hb0⟩ := pair_origin (m := 5) (n := 10) (by decide) (by decide)
  filter_upwards [ha.eventually_ne ha0, hb.eventually_ne hb0] with q h1 h2
  exact scaledX_clear_pair q _ _ h1 h2

end
end Q494.Eta
