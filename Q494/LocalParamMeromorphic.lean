import Q494.LocalParamGermJoin

noncomputable section
namespace Q494.ParamGerm
open Filter Topology PowerSeries
variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def G : PowerSeries ℂ →+* LaurentSeries ℂ := algebraMap _ _

theorem injective_G : Function.Injective G := by
  intro a b hab
  ext n
  have h := congrArg (fun x : LaurentSeries ℂ => x.coeff (n : ℤ)) hab
  change (a : LaurentSeries ℂ).coeff (n : ℤ) = (b : LaurentSeries ℂ).coeff (n : ℤ) at h
  simpa only [PowerSeries.coeff_coe, Int.natCast_nonneg, not_false_eq_true,
    Int.natAbs_natCast, if_neg (Int.natCast_nonneg n).not_gt] using h

abbrev D (h : Tendsto z l (𝓝 0)) := Localization (Submonoid.powers (parameter h))

def includeReg (h : Tendsto z l (𝓝 0)) : ring l z →+* D h := algebraMap _ _

def scalar (h : Tendsto z l (𝓝 0)) : ℂ →+* D h :=
  (includeReg h).comp (constants l z)

theorem unit_images {S : Type*} [CommRing S] (h : Tendsto z l (𝓝 0))
    (f : ring l z →+* S) (hf : IsUnit (f (parameter h)))
    (a : Submonoid.powers (parameter h)) : IsUnit (f a) := by
  obtain ⟨a,n,rfl⟩ := a
  rw [map_pow]
  exact hf.pow n

def F (h : Tendsto z l (𝓝 0)) : D h →+* LaurentSeries ℂ :=
  IsLocalization.lift (unit_images h (G.comp (expansion l z)) (by
    change IsUnit (G X)
    apply isUnit_iff_ne_zero.mpr
    intro he
    exact PowerSeries.X_ne_zero (injective_G (he.trans (map_zero G).symm))))

def ev (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (i : ι) : D h →+* ℂ :=
  IsLocalization.lift (unit_images h (eval l z i) (isUnit_iff_ne_zero.mpr (hn i)))

theorem F_reg (h : Tendsto z l (𝓝 0)) (a : ring l z) :
    F h (includeReg h a) = G (expansion l z a) := by
  rw [F, includeReg, IsLocalization.lift_eq]
  rfl

theorem ev_reg (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (i : ι) (a : ring l z) :
    ev h hn i (includeReg h a) = eval l z i a := by
  rw [ev, includeReg, IsLocalization.lift_eq]

theorem F_scalar (h : Tendsto z l (𝓝 0)) (x : ℂ) :
    F h (scalar h x) = G (PowerSeries.C x) :=
  F_reg h (constants l z x)

theorem ev_scalar (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (i : ι) (x : ℂ) :
    ev h hn i (scalar h x) = x :=
  ev_reg h hn i (constants l z x)

theorem reg_zero [l.NeBot] (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (a : ring l z) (ha : ∀ i, eval l z i a = 0) : a = 0 := by
  have hs := CurveValue.param_germ_zero (l := l) (eval l z) (expansion l z)
    (parameter h) rfl (Eventually.of_forall hn) (divisible h hn) regular a
    (Eventually.of_forall ha)
  apply Subtype.ext
  exact Prod.ext (funext ha) hs

theorem ext_ev [l.NeBot] (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    {a b : D h} (he : ∀ i, ev h hn i a = ev h hn i b) : a = b := by
  apply sub_eq_zero.mp
  obtain ⟨⟨u,v⟩,hu⟩ := IsLocalization.surj (Submonoid.powers (parameter h)) (a-b)
  change (a-b) * includeReg h v = includeReg h u at hu
  have hu0 : u = 0 := by
    apply reg_zero h hn
    intro i
    rw [← ev_reg h hn i u, ← hu, map_mul, map_sub, he i, sub_self, zero_mul]
  rw [hu0,map_zero] at hu
  exact (IsLocalization.map_units (D h) v).mul_left_inj.mp (hu.trans (zero_mul _).symm)

end Q494.ParamGerm
