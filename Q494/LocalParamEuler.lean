import Q494.LocalParamAnalytic

namespace Q494.CurveValue
open Q494.Newton PowerSeries Filter Topology
variable {R K : Type*} [CommRing R] [CommRing K] {ι : Type*} {l : Filter ι} [l.NeBot]
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000

theorem param_phi_euler (ev : ι → R →+* ℂ) (π : R →+* PowerSeries ℂ)
    (z a c : R) (hz : π z = X) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hdiv : ∀ f, constantCoeff (π f) = 0 → z ∣ f)
    (reg : ∀ f, Tendsto (fun i => ev i f) l (𝓝 (constantCoeff (π f))))
    (hpoint : ∀ᶠ i in l, ∃ u v : ℂ,
      ev i a = ev i z * u ∧ ev i c = (ev i z)^3 * v ∧ phi u v = 0)
    (A b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hab : b * A = 1)
    (ha : π a = PowerSeries.map (Int.castRingHom ℂ) A)
    (hc : π c = PowerSeries.subst (X^3) (PowerSeries.map (Int.castRingHom ℂ) A))
    (B : PowerSeries K) (hB : PowerSeries.map (Int.castRingHom K) b = B)
    (U V : LaurentSeries K) (hu : ((X*B : PowerSeries K) : LaurentSeries K)*U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*B) : PowerSeries K) : LaurentSeries K)*V = 1) :
    phi U V = 0 := by
  refine param_phi_reduce b hb B hB (param_phi_integral b ?_) U V hu hv
  intro u v hx hy
  have hprod : PowerSeries.map (Int.castRingHom ℂ) b *
      PowerSeries.map (Int.castRingHom ℂ) A = 1 := by rw [← map_mul, hab, map_one]
  obtain ⟨hx',hy'⟩ := param_scaled_inverse _ _ hprod u v hx hy
  exact param_phi_scaled ev π z a c hz hn hdiv reg hpoint u v
    (by rw [ha]; exact hx') (by rw [hc]; exact hy')

theorem param_point_of_product {M : Type*} (ev : ι → R →+* ℂ) (z a c : R)
    (X A B C D : M → ℂ) (τ : ι → M)
    (hxa : ∀ᶠ i in l, ev i a = ev i z * X (τ i) ∧ ev i c = (ev i z)^3 * A (τ i))
    (hprod : ∀ t y, (y-A t)*(y-B t)*(y-C t)*(y-D t) = phi (X t) y) :
    ∀ᶠ i in l, ∃ u v : ℂ, ev i a = ev i z * u ∧ ev i c = (ev i z)^3 * v ∧ phi u v = 0 := by
  filter_upwards [hxa] with i hi
  refine ⟨X (τ i), A (τ i), hi.1, hi.2, ?_⟩
  rw [← hprod, sub_self, zero_mul, zero_mul, zero_mul]

end Q494.CurveValue
