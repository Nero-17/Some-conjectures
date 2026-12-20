import Q494.T1InertQParam
import Q494.T1InertAnalytic
import Q494.LocalParamCompose
import Q494.T1InertGermUnit

namespace Q494.Modular
open Filter Topology Function Q494.ParamGerm
set_option maxHeartbeats 2200000

variable {ι : Type} {l : Filter ι} {m : Filter ℂ} {τ : ι → ℂ}

theorem inert_base_mem (h : Tendsto (fun j => Periodic.qParam 1 (τ j / 31)) l (𝓝 0))
    (ht : Tendsto τ l m) (f : ℂ → ℂ) (B : PowerSeries ℂ)
    (hb : (f,B) ∈ ParamGerm.ring m (Periodic.qParam 1)) :
    ((fun j => f (τ j)), inertAt31 B) ∈
      ParamGerm.ring l (fun j => Periodic.qParam 1 (τ j / 31)) := by
  unfold inertAt31
  rw [cuspSubst_apply]
  exact compose_power h τ ht 31 (by decide) (fun j => inertQ_pow31 (τ j))
    (⟨(f,B),hb⟩ : ParamGerm.ring m (Periodic.qParam 1))

theorem inert_branch_mem (h : Tendsto (fun j => Periodic.qParam 1 (τ j / 31)) l (𝓝 0))
    (i : Option (ZMod 31)) (ht : Tendsto (fun j => fracAct (hecke 31 i) (τ j)) l m)
    (f : ℂ → ℂ) (B : PowerSeries ℂ)
    (hb : (f,B) ∈ ParamGerm.ring m (Periodic.qParam 1)) :
    ((fun j => f (fracAct (hecke 31 i) (τ j))),
      inertBranch31 (Periodic.qParam 1 (1/31)) i B) ∈
      ParamGerm.ring l (fun j => Periodic.qParam 1 (τ j / 31)) := by
  let a : ParamGerm.ring m (Periodic.qParam 1) := ⟨(f,B),hb⟩
  cases i with
  | none =>
    rw [inertBranch31, cuspSubst_apply]
    exact compose_power h _ ht (31^2) (by decide) (fun j => inertQ_none (τ j)) a
  | some i =>
    rw [inertBranch31, cuspSubst_apply]
    exact compose_scale h _ ht (Periodic.qParam 1 (1/31) ^ i.val)
      (fun j => inertQ_some (τ j) i) a

theorem inert_slash_formula (k : ℕ) (N : ℂ → ℂ) (i : Option (ZMod 31)) (w a : ℂ) :
    (if i = none then (31 : ℂ)^(2*k) else 1) *
      N (fracAct (hecke 31 i) w) * (a⁻¹)^k =
    (31 : ℂ)^k * (slashEven k N (hecke 31 i) w / a^k) := by
  unfold slashEven
  generalize N (fracAct (hecke 31 i) w) = b
  cases i with
  | none =>
    norm_num [hecke, rowValue, Matrix.det_fin_two, inv_pow, div_eq_mul_inv]
    rw [two_mul, pow_add]
    ring
  | some i =>
    norm_num [hecke, rowValue, Matrix.det_fin_two, inv_pow, div_eq_mul_inv]
    rw [two_mul, pow_add]
    have hn : (31 : ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp <;> simp

end Q494.Modular
