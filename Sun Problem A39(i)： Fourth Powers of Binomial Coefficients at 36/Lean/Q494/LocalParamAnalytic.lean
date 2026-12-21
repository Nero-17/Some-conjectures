import Q494.LocalParamCast

namespace Q494.CurveValue
open Q494.Newton PowerSeries Filter Topology
variable {R S : Type*} [CommRing R] [CommRing S]

def paramHomogeneous (z a b : R) : R :=
  z^2*(a^4+b^4) - a^3*b^3 + 12*z*a^2*b^2*(a+b)
  + 18*z^2*a*b*(a^2+b^2) - 48*z^3*(a^3+b^3)
  + 387*z^2*a^2*b^2 + 288*z^3*a*b*(a+b) + 864*z^4*(a^2+b^2)
  - 9568*z^4*a*b - 6912*z^5*(a+b) + 20736*z^6

theorem paramHomogeneous_map (f : R →+* S) (z a b : R) :
    f (paramHomogeneous z a b) = paramHomogeneous (f z) (f a) (f b) := by
  simp only [paramHomogeneous, map_pow, map_mul, map_add, map_sub, map_ofNat]

theorem paramHomogeneous_eq {x y U V : R} (hx : x*U = 1) (hy : y*V = 1) :
    paramHomogeneous (x*y) y x = (x*y)^6*phi U V := by
  have h (z : R) : paramHomogeneous z (z*U) (z*V) = z^6 * phi U V := by
    unfold paramHomogeneous phi
    ring
  have hu : x*y*U = y := by rw [mul_comm x, mul_assoc, hx, mul_one]
  have hv : x*y*V = x := by rw [mul_assoc, hy, mul_one]
  rw [← h, hu, hv]

variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem param_germ_zero (ev : ι → R →+* ℂ) (π : R →+* PowerSeries ℂ) (z : R)
    (hz : π z = X) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hdiv : ∀ a, constantCoeff (π a) = 0 → z ∣ a)
    (reg : ∀ a, Tendsto (fun i => ev i a) l (𝓝 (constantCoeff (π a))))
    (f : R) (hf : ∀ᶠ i in l, ev i f = 0) : π f = 0 := by
  have h0 (a : R) (ha : ∀ᶠ i in l, ev i a = 0) : constantCoeff (π a) = 0 :=
    tendsto_nhds_unique (reg a) (tendsto_const_nhds.congr' (by
      filter_upwards [ha] with i hi
      exact hi.symm))
  ext n
  rw [map_zero]
  induction n generalizing f with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, h0 f hf]
  | succ n ih =>
    obtain ⟨g, rfl⟩ := hdiv f (h0 f hf)
    rw [map_mul, hz, coeff_succ_X_mul]
    apply ih
    filter_upwards [hn, hf] with i hi he
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hi

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
theorem param_phi_analytic (ev : ι → R →+* ℂ) (π : R →+* PowerSeries ℂ)
    (z t y : R) (hz : π z = X) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hdiv : ∀ a, constantCoeff (π a) = 0 → z ∣ a)
    (reg : ∀ a, Tendsto (fun i => ev i a) l (𝓝 (constantCoeff (π a))))
    (hpoint : ∀ᶠ i in l, ∃ u v : ℂ, ev i t * u = 1 ∧ ev i y * v = 1 ∧ phi u v = 0)
    (U V : LaurentSeries ℂ)
    (hu : (π t : LaurentSeries ℂ) * U = 1)
    (hv : (π y : LaurentSeries ℂ) * V = 1) : phi U V = 0 := by
  have hf : ∀ᶠ i in l, ev i (paramHomogeneous (t*y) y t) = 0 := by
    filter_upwards [hpoint] with i hi
    obtain ⟨u,v,ht,hy,he⟩ := hi
    rw [paramHomogeneous_map, map_mul, paramHomogeneous_eq ht hy, he, mul_zero]
  have h := param_germ_zero ev π z hz hn hdiv reg _ hf
  let q := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
  have he : (q.comp π) (paramHomogeneous (t*y) y t) = 0 := by
    rw [RingHom.comp_apply, h, map_zero]
  rw [paramHomogeneous_map, map_mul] at he
  change paramHomogeneous ((π t : LaurentSeries ℂ)*(π y : LaurentSeries ℂ))
    (π y : LaurentSeries ℂ) (π t : LaurentSeries ℂ) = 0 at he
  rw [paramHomogeneous_eq hu hv] at he
  apply (((IsUnit.of_mul_eq_one U hu).mul (IsUnit.of_mul_eq_one V hv)).pow 6).mul_left_cancel
  rw [he, mul_zero]

theorem param_phi_scaled (ev : ι → R →+* ℂ) (π : R →+* PowerSeries ℂ)
    (z a c : R) (hz : π z = X) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hdiv : ∀ f, constantCoeff (π f) = 0 → z ∣ f)
    (reg : ∀ f, Tendsto (fun i => ev i f) l (𝓝 (constantCoeff (π f))))
    (hpoint : ∀ᶠ i in l, ∃ u v : ℂ,
      ev i a = ev i z * u ∧ ev i c = (ev i z)^3 * v ∧ phi u v = 0)
    (U V : LaurentSeries ℂ)
    (hu : (π a : LaurentSeries ℂ) = ((X : PowerSeries ℂ) : LaurentSeries ℂ)*U)
    (hv : (π c : LaurentSeries ℂ) = ((X : PowerSeries ℂ) : LaurentSeries ℂ)^3*V) :
    phi U V = 0 := by
  have hom {D : Type} [CommRing D] (r u v : D) :
      paramHomogeneous (r^3) (r^2*(r*u)) (r^3*v) = (r^3)^6*phi u v := by
    unfold paramHomogeneous phi
    ring
  have hf : ∀ᶠ i in l, ev i (paramHomogeneous (z^3) (z^2*a) c) = 0 := by
    filter_upwards [hpoint] with i hi
    obtain ⟨u,v,ht,hy,he⟩ := hi
    rw [paramHomogeneous_map, map_mul, map_pow, map_pow, ht, hy, hom, he, mul_zero]
  have h := param_germ_zero ev π z hz hn hdiv reg _ hf
  let q := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
  have he : (q.comp π) (paramHomogeneous (z^3) (z^2*a) c) = 0 := by
    rw [RingHom.comp_apply, h, map_zero]
  rw [paramHomogeneous_map, map_mul, map_pow, map_pow] at he
  have hq : (q.comp π) z = ((X : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [RingHom.comp_apply, hz]
    rfl
  have ha : (q.comp π) a = ((X : PowerSeries ℂ) : LaurentSeries ℂ)*U := hu
  have hc : (q.comp π) c = ((X : PowerSeries ℂ) : LaurentSeries ℂ)^3*V := hv
  rw [hq, ha, hc, hom] at he
  have hx : ((X : PowerSeries ℂ) : LaurentSeries ℂ) ≠ 0 := by
    intro hx
    have he' := congrArg (fun s : LaurentSeries ℂ => s.coeff 1) hx
    simp [PowerSeries.coeff_coe, PowerSeries.coeff_X] at he'
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (pow_ne_zero _ hx))

theorem param_scaled_inverse (a b : PowerSeries ℂ) (hab : b*a = 1)
    (U V : LaurentSeries ℂ)
    (hu : ((X*b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*b) : PowerSeries ℂ) : LaurentSeries ℂ)*V = 1) :
    (a : LaurentSeries ℂ) = ((X : PowerSeries ℂ) : LaurentSeries ℂ)*U ∧
    ((PowerSeries.subst (X^3) a : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((X : PowerSeries ℂ) : LaurentSeries ℂ)^3*V := by
  let q := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
  let g := cuspSubst ((X : PowerSeries ℂ)^3) (by simp)
  have aux (f : PowerSeries ℂ →+* LaurentSeries ℂ) (W : LaurentSeries ℂ)
      (h : f (X*b)*W = 1) : f a = f X * W := by
    have he : f b * f a = 1 := by rw [← map_mul, hab, map_one]
    apply (IsUnit.of_mul_eq_one _ he).mul_left_cancel
    rw [he, ← mul_assoc, mul_comm (f b), ← map_mul, h]
  constructor
  · exact aux q U hu
  · have hh : (q.comp g) (X*b) * V = 1 := by
      rw [RingHom.comp_apply, show g (X*b) = PowerSeries.subst (X^3) (X*b) from
        cuspSubst_apply _ _ _]
      exact hv
    have h := aux (q.comp g) V hh
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show g a = PowerSeries.subst (X^3) a from cuspSubst_apply _ _ _,
      show g X = X^3 from cuspSubst_X _ _, map_pow] at h
    exact h

end Q494.CurveValue
