import Q494.EtaEulerAnalytic
import Q494.EtaIntegral
import Q494.LocalParamGermJoin

noncomputable section
namespace Q494.Eta.XCert
open Filter Topology PowerSeries Q494.ParamGerm
set_option maxHeartbeats 1800000

def partialEuler (q : ℂ) (m n : ℕ) :=
  ∏ i ∈ Finset.range n, (1 - q ^ (m * (i + 1)))

theorem euler_bound_finite {q : ℂ} (hq : ‖q‖ ≤ 1/4) {m : ℕ} (hm : 0 < m)
    (N n : ℕ) (hn : n ≤ N) :
    ‖partialEuler q m N - partialEuler q m n‖ ≤ 4*(‖q‖^(n+1)-‖q‖^(N+1)) := by
  induction N generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this]
  | succ N ih =>
    by_cases he : n = N+1
    · simp [he]
    have hb : ‖partialEuler q m N‖ ≤ 2 := by
      have hu := ih 0 (Nat.zero_le _)
      rw [show partialEuler q m 0 = 1 by simp [partialEuler], zero_add, pow_one] at hu
      have he' := norm_add_le (partialEuler q m N - 1) 1
      rw [sub_add_cancel, norm_one] at he'
      linarith [show 0 ≤ ‖q‖^(N+1) by positivity]
    have hd : ‖partialEuler q m (N+1) - partialEuler q m N‖ ≤ 2*‖q‖^(N+1) := by
      have he' : partialEuler q m (N+1) - partialEuler q m N =
          -(partialEuler q m N * q^(m*(N+1))) := by
        unfold partialEuler
        rw [Finset.prod_range_succ]
        ring
      rw [he',norm_neg,norm_mul,norm_pow]
      exact mul_le_mul hb (pow_le_pow_of_le_one (norm_nonneg _) (by linarith)
        (show N+1 ≤ m*(N+1) by simpa using Nat.mul_le_mul_right (N+1) hm)) (by positivity)
        (by norm_num)
    have hx := dist_triangle (partialEuler q m (N+1)) (partialEuler q m N) (partialEuler q m n)
    simp only [dist_eq_norm] at hx
    rw [pow_succ ‖q‖ (N+1)]
    refine (hx.trans (add_le_add hd (ih n (by omega)))).trans ?_
    have huv : ‖q‖^(N+1) * ‖q‖ ≤ ‖q‖^(N+1) * (1/2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [huv]

theorem euler_bound {q : ℂ} (hq : ‖q‖ ≤ 1/4) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ‖etaEuler q m - partialEuler q m n‖ ≤ 4*‖q‖^(n+1) := by
  have ht : Tendsto (partialEuler q m) atTop (𝓝 (etaEuler q m)) :=
    tendsto_etaEuler (by linarith) hm
  apply le_of_tendsto ((ht.sub_const (partialEuler q m n)).norm)
  filter_upwards [eventually_ge_atTop n] with N hn
  linarith [euler_bound_finite hq hm N n hn, show 0 ≤ ‖q‖^(N+1) by positivity]

variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}

theorem euler_mem (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (m : ℕ) (hm : 0 < m) :
    ((fun i => etaEuler (z i) m), PowerSeries.map (Int.castRingHom ℂ) (formalEuler m)) ∈
      ParamGerm.ring l z := by
  apply of_approx h
  intro n
  let a : ParamGerm.ring l z := ∏ i ∈ Finset.range n, (1 - parameter h ^ (m*(i+1)))
  have ha (i : ι) : eval l z i a = partialEuler (z i) m n := by
    simp only [a, map_prod, map_sub, map_one, map_pow, partialEuler]
    rfl
  refine ⟨a, fun i => (etaEuler (z i) m - partialEuler (z i) m n) / (z i)^n, 0, ?_, ?_, ?_⟩
  · apply squeeze_zero_norm' _ (show Tendsto (fun i => 4*‖z i‖) l (𝓝 0) by
      simpa using h.norm.const_mul (4 : ℝ))
    filter_upwards [h.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1/4))] with i hi
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hn i)) n)]
    convert euler_bound (le_of_lt hi) hm n using 1
    ring
  · intro i
    rw [ha,mul_div_cancel₀ _ (pow_ne_zero n (hn i))]
    ring
  · have he : expansion l z a = PowerSeries.map (Int.castRingHom ℂ) (finiteEuler m n) := by
      simp only [a, finiteEuler, map_prod, map_sub, map_one, map_pow, PowerSeries.map_X]
      rfl
    rw [he]
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub,coeff_map,coeff_map,coeff_formalEuler m n k hm hk.le,sub_self]

end Q494.Eta.XCert
