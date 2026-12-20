import Q494.EtaTail
import Q494.SunEta

namespace Q494.Modular
open Filter Topology Function Q494.Eta
noncomputable section

def Jet71 (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = b ∧
    ∀ᶠ q in 𝓝 (0 : ℂ), f q = 1 + a*q + q^2*r q

variable {f g : ℂ → ℂ} {a b c d : ℂ}

theorem Jet71.mul (hf : Jet71 f a b) (hg : Jet71 g c d) :
    Jet71 (fun q => f q * g q) (a+c) (b+d+a*c) := by
  obtain ⟨r,hr,r0,er⟩ := hf
  obtain ⟨s,hs,s0,es⟩ := hg
  refine ⟨fun q => r q+s q+(a+q*r q)*(c+q*s q), by fun_prop,
    by simp [r0,s0], ?_⟩
  filter_upwards [er,es] with q h k
  rw [h,k]
  ring

theorem Jet71.inv (hf : Jet71 f a b) :
    Jet71 (fun q => (f q)⁻¹) (-a) (a^2-b) := by
  obtain ⟨r,hr,r0,er⟩ := hf
  have h0 : f 0 = 1 := by simpa using er.self_of_nhds
  have hc : ContinuousAt f 0 :=
    (show ContinuousAt (fun q : ℂ => 1 + a*q + q^2*r q) 0 by fun_prop).congr
      (EventuallyEq.symm er)
  have hn : f 0 ≠ 0 := by simp [h0]
  refine ⟨fun q => (a^2-r q+a*q*r q)/f q, ContinuousAt.div (by fun_prop) hc hn,
    by simp [r0,h0], ?_⟩
  filter_upwards [er,hc.eventually_ne hn] with q h k
  field_simp
  rw [h]
  ring

theorem Jet71.div (hf : Jet71 f a b) (hg : Jet71 g c d) :
    Jet71 (fun q => f q / g q) (a + -c) (b+(c^2-d)+a*(-c)) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Jet71.sq (hf : Jet71 f a b) :
    Jet71 (fun q => f q ^ 2) (a+a) (b+b+a*a) := by
  simpa only [pow_two] using hf.mul hf

theorem Jet71.cube (hf : Jet71 f a b) :
    Jet71 (fun q => f q ^ 3) (a+a+a) (b+b+a*a+b+(a+a)*a) := by
  simpa only [pow_succ _ 2] using hf.sq.mul hf

private theorem trim71 (m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n)
    (h : Jet71 (fun q => ∏ i ∈ Finset.range 2, (1 - q^(m*(i+1)))) a b) :
    Jet71 (fun q => ∏ i ∈ Finset.range n, (1 - q^(m*(i+1)))) a b := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have he : 2 < m*(n+1) := by nlinarith
    have k : Jet71 (fun q => 1-q^(m*(n+1))) 0 0 := by
      refine ⟨fun q => -(q^(m*(n+1)-2)), by fun_prop,
        by simp [zero_pow (show m*(n+1)-2 ≠ 0 by omega)], ?_⟩
      filter_upwards with q
      rw [mul_neg, ← pow_add, Nat.add_sub_of_le he.le]
      ring
    simpa only [Finset.prod_range_succ _ n, add_zero, mul_zero] using ih.mul k

private theorem euler71 (m : ℕ) (hm : 0 < m)
    (h : Jet71 (fun q => ∏ i ∈ Finset.range 2, (1 - q^(m*(i+1)))) a b) :
    Jet71 (fun q => etaEuler q m) a b := by
  obtain ⟨r,hr,r0,er⟩ := trim71 m 12 hm (by decide) h
  obtain ⟨s,hs,es⟩ := etaEuler_tail hm
  refine ⟨fun q => r q+q^11*s q, by fun_prop, by simp [r0], ?_⟩
  filter_upwards [er,es] with q hq eq
  rw [eq,hq]
  ring

theorem coord71_euler :
    Jet71 (fun q => etaEuler q 1) (-1) (-1) ∧
    Jet71 (fun q => etaEuler q 2) 0 (-1) ∧
    Jet71 (fun q => etaEuler q 5) 0 0 ∧
    Jet71 (fun q => etaEuler q 10) 0 0 := by
  refine ⟨euler71 1 (by decide) ?_, euler71 2 (by decide) ?_,
    euler71 5 (by decide) ?_, euler71 10 (by decide) ?_⟩
  · refine ⟨fun q => -1+q, by fun_prop, by simp, ?_⟩
    filter_upwards with q
    norm_num [Finset.prod_range_succ] <;> ring
  · refine ⟨fun q => -1-q^2+q^4, by fun_prop, by simp, ?_⟩
    filter_upwards with q
    norm_num [Finset.prod_range_succ] <;> ring
  · refine ⟨fun q => -q^3-q^8+q^13, by fun_prop, by simp, ?_⟩
    filter_upwards with q
    norm_num [Finset.prod_range_succ] <;> ring
  · refine ⟨fun q => -q^8-q^18+q^28, by fun_prop, by simp, ?_⟩
    filter_upwards with q
    norm_num [Finset.prod_range_succ] <;> ring

end
end Q494.Modular
