import Q494.ModularTrace

namespace Q494.Modular

variable {p : ℕ} [hp : Fact p.Prime]

theorem trace_cusp_ratio (H : ℂ → ℂ) (z q u v w : ℂ) (hq : q ≠ 0)
    (hu : H z = q * u) (hv : H (p * z) = q ^ p * v)
    (hw : (∑ j : ZMod p, (H ((z + j.val) / p))⁻¹) = (p : ℂ) * w) :
    q ^ (p - 1) * (∑ i, traceRoot p H (hecke p i) z) =
      u / v + (p : ℂ) ^ 3 * q ^ p * u * w := by
  have hpow : q ^ (p - 1) * q = q ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
  rw [trace_cusp, hw, hu, hv, mul_add, ← mul_div_assoc, ← mul_assoc,
    hpow, mul_div_mul_left _ _ (pow_ne_zero p hq)]
  congr 1
  calc
    _ = (p : ℂ) ^ 3 * (q ^ (p - 1) * q) * u * w := by ring
    _ = _ := by rw [hpow]

theorem trace_cusp_ratio_t (H : ℂ → ℂ) (z q u v w t b : ℂ) (hq : q ≠ 0)
    (hu : H z = q * u) (hv : H (p * z) = q ^ p * v)
    (hw : (∑ j : ZMod p, (H ((z + j.val) / p))⁻¹) = (p : ℂ) * w)
    (ht : t = q * b) :
    t ^ (p - 1) * (∑ i, traceRoot p H (hecke p i) z) =
      b ^ (p - 1) * (u / v + (p : ℂ) ^ 3 * q ^ p * u * w) := by
  rw [ht, mul_pow, mul_comm (q ^ (p - 1)), mul_assoc,
    trace_cusp_ratio H z q u v w hq hu hv hw]

end Q494.Modular
