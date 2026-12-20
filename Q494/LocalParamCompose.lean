import Q494.LocalParamGermJoin
import Q494.CuspSubst

noncomputable section
namespace Q494.ParamGerm
open Filter Topology PowerSeries
variable {ι κ : Type*} {l : Filter ι} {z : ι → ℂ} {m : Filter κ} {w : κ → ℂ}
set_option maxHeartbeats 2100000

theorem compose (h : Tendsto z l (𝓝 0)) (τ : ι → κ) (ht : Tendsto τ l m)
    (b : ring l z) (hb : ∀ i, w (τ i) = z i * eval l z i b) (a : ring m w) :
    ((fun i => eval m w (τ i) a),
      PowerSeries.subst (X * expansion l z b) (expansion m w a)) ∈ ring l z := by
  have h0 : constantCoeff (X * expansion l z b) = 0 := by simp
  let S := cuspSubst (X * expansion l z b) h0
  have hC (c : ℂ) : S (C c) = C c := by
    exact (PowerSeries.substAlgHom (R := ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero h0)).commutes c
  let B : Pair κ → Pair ι := fun u => (fun i => u.1 (τ i), S u.2)
  suffices ∀ n (u : Pair κ), Good m w n u → Good l z n (B u) by
    rw [← cuspSubst_apply _ h0]
    exact fun n => this n a.val (a.property n)
  intro n
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih =>
    intro u hu
    obtain ⟨hu,v,hv,hg⟩ := hu
    have he : B u = const ι (center u) + coordinate z * (b.val * B v) := by
      apply Prod.ext
      · funext i
        have e := congrArg (fun x : Pair κ => x.1 (τ i)) hv
        change u.1 (τ i) = center u + w (τ i) * v.1 (τ i) at e
        rw [hb,mul_assoc] at e
        exact e
      · have e : u.2 = C (center u) + X * v.2 := congrArg Prod.snd hv
        change S u.2 = C (center u) + X * (expansion l z b * S v.2)
        conv_lhs => rw [e, map_add, map_mul, hC]
        rw [show S X = X * expansion l z b from cuspSubst_X _ h0,mul_assoc]
    have hc : center (B u) = center u := by
      rw [he,map_add,center_const,map_mul,center_coord,zero_mul,add_zero]
    refine ⟨?_,b.val * B v,?_,good_mul (b.property n) (ih v hg)⟩
    · rw [hc]
      exact hu.comp ht
    · rw [hc]
      exact he

theorem compose_power (h : Tendsto z l (𝓝 0)) (τ : ι → κ) (ht : Tendsto τ l m)
    (p : ℕ) (hp : 0 < p) (hb : ∀ i, w (τ i) = z i ^ p) (a : ring m w) :
    ((fun i => eval m w (τ i) a),
      PowerSeries.subst (X ^ p) (expansion m w a)) ∈ ring l z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have e := compose h τ ht (parameter h ^ n) (by
    intro i
    rw [hb, pow_succ', map_pow]
    rfl) a
  rw [map_pow, show expansion l z (parameter h) = X from rfl, ← pow_succ'] at e
  exact e

theorem compose_scale (h : Tendsto z l (𝓝 0)) (τ : ι → κ) (ht : Tendsto τ l m)
    (c : ℂ) (hb : ∀ i, w (τ i) = c * z i) (a : ring m w) :
    ((fun i => eval m w (τ i) a),
      PowerSeries.subst (C c * X) (expansion m w a)) ∈ ring l z := by
  have e := compose h τ ht (constants l z c) (by
    intro i
    rw [hb, mul_comm c]
    rfl) a
  rw [mul_comm X] at e
  exact e

end Q494.ParamGerm
