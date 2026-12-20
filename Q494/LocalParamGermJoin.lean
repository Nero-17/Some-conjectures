import Q494.LocalParamEuler
import Q494.LocalParamGerm

noncomputable section
namespace Q494.ParamGerm
open Q494.Newton PowerSeries Filter Topology
variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}

def constants (l : Filter ι) (z : ι → ℂ) : ℂ →+* ring l z :=
  (const ι).codRestrict (ring l z) (fun c n => good_const l z n c)

theorem good_error (h : Tendsto z l (𝓝 0)) (e : Pair ι) {c : ℂ}
    (he : Tendsto e.1 l (𝓝 c)) (n : ℕ) : Good l z n (coordinate z ^ n * e) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,coordinate z ^ n * e,?_,ih⟩
    · rw [map_mul, map_pow, center_coord, zero_pow (Nat.succ_ne_zero n), zero_mul]
      have ht := (h.pow (n+1)).mul he
      rw [zero_pow (Nat.succ_ne_zero n), zero_mul] at ht
      exact ht
    · rw [map_mul, map_pow, center_coord, zero_pow (Nat.succ_ne_zero n), zero_mul,
        map_zero, zero_add, pow_succ', mul_assoc]

theorem of_approx (h : Tendsto z l (𝓝 0)) (f : ι → ℂ) (F : PowerSeries ℂ)
    (hap : ∀ n : ℕ, ∃ (a : ring l z) (e : ι → ℂ) (c : ℂ), Tendsto e l (𝓝 c) ∧
      (∀ i, f i = eval l z i a + z i ^ n * e i) ∧ X ^ n ∣ F - expansion l z a) :
    (f,F) ∈ ring l z := by
  intro n
  obtain ⟨a,e,c,ht,he,b,hb⟩ := hap n
  have heq : (f,F) = a.val + coordinate z ^ n * (e,b) := by
    apply Prod.ext
    · funext i
      exact he i
    · exact (sub_eq_iff_eq_add'.mp hb)
  rw [heq]
  exact good_add (a.property n) (good_error h (e,b) ht n)

theorem param_phi_regular {K : Type*} [CommRing K] [l.NeBot]
    (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (a c : ring l z)
    (hpoint : ∀ᶠ i in l, ∃ u v : ℂ,
      eval l z i a = z i * u ∧ eval l z i c = (z i)^3 * v ∧ phi u v = 0)
    (A b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hab : b * A = 1)
    (ha : expansion l z a = PowerSeries.map (Int.castRingHom ℂ) A)
    (hc : expansion l z c = PowerSeries.subst (X^3) (PowerSeries.map (Int.castRingHom ℂ) A))
    (B : PowerSeries K) (hB : PowerSeries.map (Int.castRingHom K) b = B)
    (U V : LaurentSeries K) (hu : ((X*B : PowerSeries K) : LaurentSeries K)*U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*B) : PowerSeries K) : LaurentSeries K)*V = 1) :
    phi U V = 0 :=
  CurveValue.param_phi_euler (l := l) (eval l z) (expansion l z) (parameter h) a c
    rfl (Eventually.of_forall hn) (divisible h hn) regular hpoint A b hb hab ha hc B hB U V hu hv

end Q494.ParamGerm
