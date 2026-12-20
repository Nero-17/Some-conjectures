import Q494.Newton
import Q494.CuspRatio

namespace Q494.Eta

variable {S : Type*} [CommRing S]

/-- Clear the denominator of J before cancelling in the cusp ring. -/
theorem cusp_J_square {x y Fx Fy sx sy α J : S}
    (hx : sx ^ 2 = (1 - 16*x)*(1 + 4*x))
    (hy : sy ^ 2 = (1 - 16*y)*(1 + 4*y))
    (hlog : α * (Fx * sx) = 3 * (Fy * sy))
    (hJ : J * (α ^ 2 * ((1 - 16*x)*(1 + 4*x))) =
      9 * ((1 - 16*y)*(1 + 4*y)))
    (hu : IsUnit (α ^ 2 * ((1 - 16*x)*(1 + 4*x)))) :
    Fx ^ 2 = J * Fy ^ 2 := by
  apply hu.mul_right_cancel
  have hs := congrArg (fun a : S => a ^ 2) hlog
  dsimp only at hs
  simp only [mul_pow, hx, hy] at hs
  linear_combination hs - Fy ^ 2 * hJ

/-- The inverse witnesses are for J^p and 2 in the localization. -/
def correctedRatio (p : ℕ) (J Jstar invJp half : S) : S :=
  J ^ ((p-1)/2) * (1 + (Jstar * invJp - 1) * half)

theorem correctedRatio_square (p : ℕ) (ho : Odd p)
    {J Jstar invJp half : S} (hp : (p : S)^2 = 0)
    (hv : J ^ p * invJp = 1) (hh : 2 * half = 1)
    (hd : (p : S) ∣ Jstar - J ^ p) :
    correctedRatio p J Jstar invJp half ^ 2 * J = Jstar := by
  have he : (p-1)/2 * 2 + 1 = p := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hn : (Jstar * invJp - 1)^2 = 0 := by
    have ht : Jstar * invJp - 1 = (Jstar - J ^ p) * invJp := by
      rw [sub_mul, hv]
    rw [ht, mul_pow, Newton.multiple_sq hp hd, zero_mul]
  have hc : (1 + (Jstar * invJp - 1) * half)^2 = Jstar * invJp := by
    linear_combination half ^ 2 * hn + (Jstar * invJp - 1) * hh
  unfold correctedRatio
  rw [mul_pow, hc, ← pow_mul]
  calc
    _ = J ^ ((p-1)/2 * 2 + 1) * invJp * Jstar := by rw [pow_succ]; ring
    _ = Jstar := by rw [he, hv, one_mul]

/-- Transport the Frobenius congruence through the denominator of J. -/
theorem jacobian_congr (p : ℕ) {J Jstar a b astar bstar v : S}
    (h : J*b = a) (hs : Jstar*bstar = astar) (hv : bstar*v = 1)
    (ha : (p : S) ∣ astar - a^p) (hb : (p : S) ∣ bstar - b^p) :
    (p : S) ∣ Jstar - J^p := by
  rw [← h, mul_pow, ← hs] at ha
  have he : Jstar - J^p =
      (Jstar*bstar - J^p*b^p - J^p*(bstar - b^p))*v := by
    linear_combination (J^p - Jstar) * hv
  rw [he]
  exact dvd_mul_of_dvd_left (dvd_sub ha (dvd_mul_of_dvd_right hb _)) _

theorem correctedRatio_sign (p : ℕ) (ho : Odd p)
    {J Jstar invJp half Fx Fy FT FT3 : S}
    (hv : J ^ p * invJp = 1) (hd : (p : S) ∣ Jstar - J ^ p)
    (hx : Fx ^ 2 = J * Fy ^ 2)
    (ht : (p : S) ∣ FT - Fx^p) (ht3 : (p : S) ∣ FT3 - Fy^p) :
    (p : S) ∣ FT * Fy - correctedRatio p J Jstar invJp half * (FT3 * Fx) := by
  have he : 2 * ((p-1)/2) + 1 = p := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hpow : Fx^p * Fy = J^((p-1)/2) * (Fy^p * Fx) := by
    conv_lhs => arg 1; rw [← he, pow_succ, pow_mul, hx, mul_pow]
    conv_rhs => arg 2; arg 1; rw [← he, pow_succ, pow_mul]
    ring
  have hr : (p : S) ∣ correctedRatio p J Jstar invJp half - J^((p-1)/2) := by
    unfold correctedRatio
    rw [mul_add, mul_one, add_sub_cancel_left, show Jstar * invJp - 1 =
      (Jstar - J^p) * invJp by rw [sub_mul, hv]]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
  have hi : FT * Fy - correctedRatio p J Jstar invJp half * (FT3 * Fx) =
      (FT - Fx^p)*Fy - ((correctedRatio p J Jstar invJp half - J^((p-1)/2)) *
      (FT3 * Fx) + (FT3 - Fy^p)*(J^((p-1)/2)*Fx)) := by
    linear_combination hpow
  rw [hi]
  exact dvd_sub (dvd_mul_of_dvd_left ht _)
    (dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left ht3 _))

end Q494.Eta
