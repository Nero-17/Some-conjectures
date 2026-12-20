import Q494.DigitWTheta

namespace Q494
open PowerSeries

theorem digit_W_poly (p : ℕ) (Z : PowerSeries (ZMod p))
    (hB : (((franelA p).map (Int.castRingHom (ZMod p))) : PowerSeries (ZMod p)) * Z =
      ((doubleLog p) : PowerSeries (ZMod p)))
    (hθ : (1 + digitTheta Z) *
      (((franelA p).map (Int.castRingHom (ZMod p))) : PowerSeries (ZMod p)) =
        (franelD X)^((p-1)/2)) : DoubleW p := by
  have h := congrArg digitTheta hB
  rw [digitTheta_mul, digitTheta_poly, digitTheta_poly] at h
  unfold DoubleW
  dsimp only
  have hn (n : ℕ) : ((n : Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
      (n : PowerSeries (ZMod p)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Polynomial.coe_add, ih, Polynomial.coe_one, Nat.cast_succ]
  have h12 : ((12 : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = 12 := by
    simpa only [Nat.cast_ofNat] using hn 12
  have h64 : ((64 : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = 64 := by
    simpa only [Nat.cast_ofNat] using hn 64
  apply Polynomial.coe_injective (R := ZMod p)
  simp only [franelD, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one, h12, h64]
  unfold franelD at hθ
  rw [← hθ, ← h, ← hB]
  ring

end Q494

