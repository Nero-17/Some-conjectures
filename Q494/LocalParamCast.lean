import Q494.LocalParamLaurent

noncomputable section
namespace Q494.CurveValue
open Q494.Newton PowerSeries
variable {K : Type*} [CommRing K]
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

def paramCast (K : Type*) [CommRing K] : LaurentSeries ℤ →+* LaurentSeries K where
  toFun s := s.map (Int.castRingHom K)
  map_one' := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [HahnSeries.coeff_one, hi, Ne.symm hi]
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp
  map_mul' a b := by exact HahnSeries.map_mul (Int.castRingHom K).toNonUnitalRingHom

theorem paramCast_injective [CharZero K] : Function.Injective (paramCast K) := by
  intro a b h
  ext i
  have he := congrArg (fun s : LaurentSeries K => s.coeff i) h
  change (a.coeff i : K) = (b.coeff i : K) at he
  exact_mod_cast he

theorem paramCast_coe (f : PowerSeries ℤ) :
    paramCast K (f : LaurentSeries ℤ) =
      (PowerSeries.map (Int.castRingHom K) f : LaurentSeries K) := by
  ext i
  change Int.castRingHom K ((f : LaurentSeries ℤ).coeff i) = _
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero _
  · rw [coeff_map]

theorem paramCast_subst (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom K) (PowerSeries.subst ((X : PowerSeries ℤ)^3) f) =
      PowerSeries.subst ((X : PowerSeries K)^3) (PowerSeries.map (Int.castRingHom K) f) := by
  rw [← PowerSeries.expand_apply 3 (by decide), ← PowerSeries.expand_apply 3 (by decide)]
  ext n
  rw [coeff_map]
  by_cases h : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · have h1 : coeff n (PowerSeries.expand 3 (by decide) f) = 0 := by
      apply PowerSeries.coeff_expand_of_not_dvd
      exact h
    have h2 : coeff n (PowerSeries.expand 3 (by decide) (PowerSeries.map (Int.castRingHom K) f)) = 0 := by
      apply PowerSeries.coeff_expand_of_not_dvd
      exact h
    rw [h1, h2, map_zero]

theorem paramCast_inverse (b : PowerSeries ℤ) (B : PowerSeries K)
    (hb : PowerSeries.map (Int.castRingHom K) b = B)
    (U V : LaurentSeries ℤ)
    (hu : ((X*b : PowerSeries ℤ) : LaurentSeries ℤ) * U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*b) : PowerSeries ℤ) : LaurentSeries ℤ) * V = 1) :
    ((X*B : PowerSeries K) : LaurentSeries K) * paramCast K U = 1 ∧
    ((PowerSeries.subst (X^3) (X*B) : PowerSeries K) : LaurentSeries K) * paramCast K V = 1 := by
  have h1 := congrArg (paramCast K) hu
  have h2 := congrArg (paramCast K) hv
  rw [map_mul, map_one, paramCast_coe, map_mul, PowerSeries.map_X, hb] at h1
  rw [map_mul, map_one, paramCast_coe, paramCast_subst, map_mul, PowerSeries.map_X, hb] at h2
  exact ⟨h1, h2⟩

theorem param_phi_integral (b : PowerSeries ℤ)
    (hphi : ∀ U V : LaurentSeries ℂ,
      ((X*PowerSeries.map (Int.castRingHom ℂ) b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1 →
      ((PowerSeries.subst (X^3) (X*PowerSeries.map (Int.castRingHom ℂ) b) :
        PowerSeries ℂ) : LaurentSeries ℂ)*V = 1 → phi U V = 0)
    (U V : LaurentSeries ℤ)
    (hu : ((X*b : PowerSeries ℤ) : LaurentSeries ℤ) * U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*b) : PowerSeries ℤ) : LaurentSeries ℤ) * V = 1) :
    phi U V = 0 := by
  obtain ⟨h1, h2⟩ := paramCast_inverse (K := ℂ) b _ rfl U V hu hv
  apply paramCast_injective (K := ℂ)
  rw [map_phi, map_zero]
  exact hphi _ _ h1 h2

theorem param_phi_reduce (b : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (B : PowerSeries K) (hB : PowerSeries.map (Int.castRingHom K) b = B)
    (hphi : ∀ U V : LaurentSeries ℤ, ((X*b : PowerSeries ℤ) : LaurentSeries ℤ)*U = 1 →
      ((PowerSeries.subst (X^3) (X*b) : PowerSeries ℤ) : LaurentSeries ℤ)*V = 1 →
        phi U V = 0)
    (U V : LaurentSeries K) (hu : ((X*B : PowerSeries K) : LaurentSeries K)*U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*B) : PowerSeries K) : LaurentSeries K)*V = 1) :
    phi U V = 0 := by
  obtain ⟨u,v,_,hx,hy⟩ := param_coordinates (X*b) b rfl hb
  obtain ⟨h1,h2⟩ := paramCast_inverse b B hB u v hx hy
  have he1 : U = paramCast K u := (IsUnit.of_mul_eq_one U hu).mul_left_cancel (hu.trans h1.symm)
  have he2 : V = paramCast K v := (IsUnit.of_mul_eq_one V hv).mul_left_cancel (hv.trans h2.symm)
  rw [he1, he2, ← map_phi, hphi u v hx hy, map_zero]

end Q494.CurveValue
