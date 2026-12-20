import Q494.DigitTraceHecke
import Q494.DigitTraceQ
import Q494.DigitTraceSmall
import Q494.DigitTraceSymm

namespace Q494.Modular
open Filter Function.Periodic
open scoped Topology

theorem digit_growth {ι : Type*} {l : Filter ι}
    (p : ℕ) [Fact p.Prime] (hp : 1 < p) (H : ℂ → ℂ)
    (hu : ∀ z : ι → ℂ, Tendsto (fun i => qParam 1 (z i)) l (𝓝 0) →
      Tendsto (fun i => H (z i) / qParam 1 (z i)) l (𝓝 1))
    (z : ι → ℂ) (hz : Tendsto (fun i => qParam 1 (z i)) l (𝓝 0))
    (hn : ∀ i, qParam 1 (z i) ≠ 0) :
    Tendsto (fun i => (qParam 1 (z i))^(p-1) * traceRoot p H (hecke p none) (z i)) l (𝓝 1) ∧
    ∀ j : ZMod p, Tendsto (fun i => traceRoot p H (hecke p (some j)) (z i)) l (𝓝 0) := by
  have h0 : 0 < p := by omega
  constructor
  · have hq : Tendsto (fun i => qParam 1 ((p : ℂ)*z i)) l (𝓝 0) := by
      simpa only [digit_q_none, zero_pow h0.ne'] using hz.pow p
    have hd := hu _ hq
    simp only [digit_q_none] at hd
    simp only [digit_root_none p h0]
    exact digit_limit_scaled p hp _ _ _ hn (hu z hz) hd
  · intro j
    let w := fun i => (z i + (j.val : ℂ))/(p : ℂ)
    have he (i : ι) : (qParam 1 (w i))^p = qParam 1 (z i) := digit_q_some p h0 j _
    have hr := digit_q_root p h0 (fun i => qParam 1 (w i)) (l := l) (by simpa only [he] using hz)
    simp only [digit_root_some p h0]
    exact digit_limit_regular p hp _ _ _ hn (hu z hz) _ hr he (hu w hr)

theorem digit_growth_sum {ι J : Type*} [Fintype J] {l : Filter ι}
    (p : ℕ) (hp : 1 < p) (q x : ι → ℂ) (g : ι → Option J → ℂ)
    (hq : Tendsto q l (𝓝 0)) (hx : Tendsto (fun i => q i * x i) l (𝓝 1))
    (hn : Tendsto (fun i => (q i)^(p-1) * g i none) l (𝓝 1))
    (hs : ∀ j, Tendsto (fun i => g i (some j)) l (𝓝 0)) :
    Tendsto (fun i => q i ^ p * (x i * ∑ j, g i j)) l (𝓝 1) := by
  have h0 := hq.pow (p-1)
  rw [zero_pow (by omega : p-1 ≠ 0)] at h0
  have hsum : Tendsto (fun i => ∑ j : J, g i (some j)) l (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => hs j)
  have h := hx.mul (hn.add (h0.mul hsum))
  rw [zero_mul, add_zero, one_mul] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  rw [Fintype.sum_option, show q i^p = q i^(p-1) * q i by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]]
  ring

theorem digit_growth_symm {ι J : Type*} [Fintype J] {l : Filter ι}
    (p : ℕ) (hp : 1 < p) (q x : ι → ℂ) (g : ι → Option J → ℂ)
    (hq : Tendsto q l (𝓝 0)) (hx : Tendsto (fun i => q i * x i) l (𝓝 1))
    (hn : Tendsto (fun i => (q i)^(p-1) * g i none) l (𝓝 1))
    (hs : ∀ j, Tendsto (fun i => g i (some j)) l (𝓝 0)) (k : ℕ) :
    ∃ c : ℂ, Tendsto (fun i => q i ^ (2*p) *
      (x i ^ (p+1) * (∏ j, (Polynomial.X - Polynomial.C (g i j))).coeff k)) l (𝓝 c) := by
  have h0 := hq.pow (p-1)
  rw [zero_pow (by omega : p-1 ≠ 0)] at h0
  obtain ⟨c,hc⟩ := digit_symm_limit g _ h0 hn hs k
  have h := (hx.pow (p+1)).mul hc
  rw [one_pow, one_mul] at h
  refine ⟨c,h.congr' (Eventually.of_forall fun i => ?_)⟩
  dsimp
  rw [show 2*p = (p+1)+(p-1) by omega, pow_add, mul_pow]
  ring

end Q494.Modular
