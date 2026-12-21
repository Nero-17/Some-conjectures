import Q494.DigitTraceParam
import Q494.SunFinal
import Q494.Jet50Trace
import Q494.Trace67Integer
import Q494.Trace67Pole
import Q494.Trace67Den

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert PowerSeries Filter Function UpperHalfPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 320000

private theorem trace67_rotation (u : PowerSeries ℤ) (hu : constantCoeff u = 1) :
    ∃ r : PowerSeries ℤ, u * (1 + X*r) = 1 := by
  have hi : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨w,hw⟩ := hi.exists_right_inv
  have hw0 := congrArg (constantCoeff (R := ℤ)) hw
  rw [map_mul, hu, one_mul, map_one] at hw0
  have hd : X ∣ w - 1 := by
    rw [← pow_one (X : PowerSeries ℤ)]
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hn0 : n = 0 := by omega
    rw [hn0, coeff_zero_eq_constantCoeff_apply, map_sub, hw0, map_one, sub_self]
  obtain ⟨r,hr⟩ := hd
  exact ⟨r, by rw [← hr, add_comm, sub_add_cancel, hw]⟩


theorem trace67_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (hrw : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (h : 2 < p) (hne5 : p ≠ 5) :
    ∃ (e : PowerSeries ℤ) (a : CuspIntData e) (Q : PowerSeries ℤ) (A : ℕ → ℂ),
      e * etaB = etaA ∧ a.F = PowerSeries.mk franelFourth ∧
      constantCoeff Q = 0 ∧ subst Q (X*a.B) = X ∧ subst (X*a.B) Q = X ∧
      (∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
        sunT sunU z ^ (p-1) * sunHeckeTrace p z =
          ∑ n ∈ Finset.range p, A n * sunT sunU z ^ n) ∧
      (∀ n < p, ((coeff n (a.F * subst Q a.B ^ p) : ℤ) : ℂ) = A n) ∧
      (∃ R : Polynomial ℂ, ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
        actualX (z : ℂ) * sunHeckeTrace p z ^ 4 = R.eval (actualX (z : ℂ))) ∧
      (∀ n < p, IsUnit (n.factorial : ZMod (p^2)) ∧
        ∀ j < n, IsUnit ((j+1 : ℕ) : ZMod (p^2))) ∧
      (∀ n < p, ((coeff n (a.F * subst Q a.B ^ p) : ℤ) : ZMod (p^2)) =
        franelCoeff (p^2) n - (p : ZMod (p^2)) * logCoeff (p^2) n) := by
  obtain ⟨e,he,⟨a⟩⟩ := eta50_actual
  have hF := sun_identify_coefficients a (transfer56_join a he hrw)
  have hΘ := eta56_theta_mem a he
  have ht := curve50_t_mem a he
  have hp := (Fact.out : p.Prime)
  have hn10 : ¬ (p : ℤ) ∣ 10 := by
    intro hd
    have hd' : p ∣ 10 := by exact_mod_cast hd
    have he := Nat.le_of_dvd (by decide : 0 < 10) hd'
    interval_cases p <;> norm_num at *
  have hz0 : ∀ w : ℂ, 0 < w.im → actualX w = 0 → sunTheta sunU w = 0 := by
    intro w hw hx
    by_contra hn
    have ho := (sunTheta_reg w hw).analyticOrderAt_eq_zero.mpr hn
    rw [(sun_order_zero hrw hw hx).2] at ho
    norm_num at ho
  have hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z := by
    intro i w hw
    have hd : 0 < (hecke p i).det := by
      cases i <;> simp [hecke,Matrix.det_fin_two,hp.pos]
    simpa only [one_div] using sun_slash_inv_analytic hrw (hecke p i) w hd hw
  obtain ⟨w,hw',hw0⟩ := sun_onto hrw 0

  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨τ,hup,hnx,⟨j,hj⟩,hq,hn,hτ⟩ := split50_path hrw hp0
  obtain ⟨v,hv,_⟩ := jet50_inverse a hp0
  have hz : constantCoeff (X*a.B) = 0 := by simp
  have hu : constantCoeff (a.B * subst (X*a.B) a.F) = 1 := by
    rw [map_mul, a.b0, one_mul, ← cuspSubst_apply _ hz]
    exact cusp_const_subst _ hz _ a.f0
  obtain ⟨r,hr⟩ := trace67_rotation _ hu
  obtain ⟨ζ,hζ,htreg,hinf,hfin⟩ := jet56_actual a hΘ ht p τ hτ hup v hv r hr hnx

  obtain ⟨P,hd,heP⟩ := trace67_principal p (by omega)
    (sun_trace_mem hrw p hn10 hz0 hi) (principal_actual_mem hrw)
  have h0 : P.eval 0 = 0 := by
    have ew := heP ⟨w,hw'⟩
    change actualX w * _ = P.eval (actualX w) at ew
    rw [hw0, zero_mul] at ew
    exact ew.symm
  let A := fun n => P.coeff (p-n)
  have htr : ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
      sunT sunU z ^ (p-1) * sunHeckeTrace p z =
        ∑ n ∈ Finset.range p, A n * sunT sunU z ^ n :=
    fun z hz' => sun_reverse_trace hp0 hd h0 hz' (heP z)
  let u := a.B * subst (X*a.B) a.F
  have htq := jet50_trace hq hn hζ r u v a.B A
    (fun k => sunT sunU (τ k)) (fun i k => traceRoot p (sunH sunU) (hecke p i) (τ k))
    htreg hinf hfin (fun k => htr ⟨τ k,hup k⟩ (hnx k))
  obtain ⟨Q,hQ,hQt,htQ,hA⟩ := trace67_integer p hp0 A a.B u v (traceExtract p r)
    a.F a.b0 rfl hu hv htq
  let B := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.B
  let R := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.S

  obtain ⟨hu',hv'⟩ := CurveJet.cast_integral_pair p hp0 a.B u v B rfl
    (by unfold u; rw [hF]) hv
  obtain ⟨hR,hR0,hparam⟩ := CurveJet.cast_param p a.B a.S B R rfl rfl a.hs a.s0
    (by rw [← hF]; exact a.hdelta)
  have hb : constantCoeff B = 1 := by
    unfold B
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      a.b0, map_one]
  have hlog := digit_trace_hlog p h B R hb hR0 (by rw [hR]; unfold franelD; ring) hparam
  obtain ⟨c,hc,hmod,d,Y,hy,hyt,hty,_⟩ := CurveJet.digit_trace_integral p (by omega)
    A a.B u v (traceExtract p r) a.b0 htq B rfl hu' hv' hlog
  have hdens := trace67_den p (subst Y B) (by rw [← cuspSubst_apply _ hy]; exact cusp_const_subst Y hy B hb) (hlog Y hy hyt hty)
  obtain ⟨_,L,hL⟩ := trace67_pole (p := p) (by omega) hrw hn10 hz0 hi ⟨⟨w,hw'⟩,hw0⟩
  refine ⟨e,a,Q,A,he,hF,hQ,hQt,htQ,htr,hA,⟨L,fun z hz' => (hL z hz').2⟩,hdens.1,?_⟩
  intro n hn'
  have ec := Int.cast_injective (α := ℂ) ((hA n hn').trans (hc n hn').symm)
  rw [ec, hmod n hn']

#print axioms trace67_actual
end Q494.Modular



