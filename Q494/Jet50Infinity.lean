import Q494.Split50Modular
import Q494.LocalParamCompose
import Q494.T1InertGermUnit

namespace Q494.Modular
open Filter Topology PowerSeries Q494.ParamGerm Q494.Eta
variable {ι : Type*} {l : Filter ι} {z : ι → ℂ} {p : ℕ}
set_option maxHeartbeats 3200000

theorem infinity_congr (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    {a b : ι → ℂ} {A : PowerSeries ℂ} (ha : (a,A) ∈ ParamGerm.ring l z)
    (he : a =ᶠ[l] b) : (b,A) ∈ ParamGerm.ring l z := by
  apply of_approx h
  intro n
  refine ⟨⟨(a,A),ha⟩, fun i => (b i - a i) / z i ^ n, 0, ?_, ?_, ?_⟩
  · apply (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0)).congr'
    filter_upwards [he] with i hi
    simp [hi]
  · intro i
    change b i = a i + z i ^ n * ((b i - a i) / z i ^ n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n (hn i))]
    ring
  · change X ^ n ∣ A - A
    simp

theorem infinity_inverse (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    {a : ι → ℂ} {A B : PowerSeries ℂ} (ha : (a,A) ∈ ParamGerm.ring l z)
    (hab : A*B = 1) : ((fun i => (a i)⁻¹),B) ∈ ParamGerm.ring l z := by
  have hc := congrArg (constantCoeff (R := ℂ)) hab
  rw [map_mul, map_one] at hc
  have ht : Tendsto a l (𝓝 (constantCoeff A)) := (show Good l z 1 (a,A) from ha 1).1
  have he : ∀ᶠ i in l, a i ≠ 0 :=
    ht.eventually (isOpen_compl_singleton.mem_nhds (left_ne_zero_of_mul_eq_one hc :
      constantCoeff A ≠ 0))
  let b : ι → ℂ := fun i => if a i = 0 then 1 else a i
  have eq : a =ᶠ[l] b := by
    filter_upwards [he] with i hi
    simp [b, show a i ≠ 0 from hi]
  have hb := infinity_congr h hn ha eq
  have hi : ((fun i => (b i)⁻¹),B) ∈ ParamGerm.ring l z := by
    apply inverse_mem hb
    apply Prod.ext
    · funext i
      exact mul_inv_cancel₀ (show b i ≠ 0 by
        by_cases hi : a i = 0 <;> simp [b, hi])
    · exact hab
  apply infinity_congr h hn hi
  filter_upwards [eq] with i hi
  rw [hi]

theorem jet50_infinity (hp : 0 < p) (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (u v : PowerSeries ℤ)
    (hu : ((fun i => sunH sunU (τ i) / (z i)^p), PowerSeries.map (Int.castRingHom ℂ) u) ∈
      ParamGerm.ring l (fun i => z i ^ p))
    (hb : ((fun i => sunH sunU (fracAct (hecke p none) (τ i)) / ((z i)^p)^p),
      PowerSeries.map (Int.castRingHom ℂ) u) ∈ ParamGerm.ring l (fun i => (z i ^ p)^p))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1) :
    ((fun i => z i ^ (p*(p-1)) * traceRoot p (sunH sunU) (hecke p none) (τ i)),
      traceAtPowerHom hp (u*v)) ∈ ParamGerm.ring l z := by
  have hz : Tendsto (fun i => z i ^ p) l (𝓝 0) := by
    simpa only [zero_pow hp.ne'] using h.pow p
  have hx : constantCoeff ((X : PowerSeries ℤ)^p) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  have hv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hvZ
  have hsubst : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.subst (X^p) u) =
      PowerSeries.subst (PowerSeries.map (Int.castRingHom ℂ) (X^p))
        (PowerSeries.map (Int.castRingHom ℂ) u) :=
    PowerSeries.map_subst (h := Int.castRingHom ℂ) (HasSubst.of_constantCoeff_zero hx) u
  rw [map_mul, hsubst, map_pow, PowerSeries.map_X, map_one, mul_comm] at hv
  have hb' := compose_power hz id tendsto_id p hp (fun _ => rfl)
    (⟨_,hb⟩ : ParamGerm.ring l (fun i => (z i ^ p)^p))
  have hi := infinity_inverse hz (fun i => pow_ne_zero _ (hn i)) hb' hv
  have hm := (ParamGerm.ring l (fun i => z i ^ p)).mul_mem hu hi
  have hr := compose_power h id tendsto_id p hp (fun _ => rfl)
    (⟨_,hm⟩ : ParamGerm.ring l (fun i => z i ^ p))
  rw [traceAtPowerHom, RingHom.comp_apply, cuspSubst_apply, map_mul]
  have e : (fun i => z i ^ (p*(p-1)) * traceRoot p (sunH sunU) (hecke p none) (τ i)) =
      (fun i => sunH sunU (τ i) / (z i)^p *
        (sunH sunU (fracAct (hecke p none) (τ i)) / ((z i)^p)^p)⁻¹) := by
    funext i
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd : slashTwo (sunH sunU) (hecke p none) (τ i) =
        (p : ℂ) * sunH sunU (fracAct (hecke p none) (τ i)) := by
      simp [slashTwo, hecke, Matrix.det_fin_two, rowValue]
    rw [traceRoot, hd, mul_div_mul_left _ _ hp', pow_mul, inv_div]
    have ht : ((z i)^p)^p = ((z i)^p)^(p-1) * (z i)^p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [ht]
    simp only [div_eq_mul_inv]
    have hn' := pow_ne_zero p (hn i)
    field_simp <;> ring
  rw [e]
  exact hr

end Q494.Modular
