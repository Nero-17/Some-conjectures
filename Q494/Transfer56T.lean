import Q494.Curve50Germ

namespace Q494.Modular
open Filter Topology Function Q494.Eta.XCert Q494.ParamGerm PowerSeries
open Q494.Eta (actualX)

private theorem transfer56_restrict {ι κ : Type*} {l : Filter ι} {m : Filter κ}
    {q : ι → ℂ} {u : κ → ι} (hu : Tendsto u m l) (n : ℕ) (a : Pair ι)
    (ha : Good l q n a) : Good m (fun i => q (u i)) n (fun i => a.1 (u i), a.2) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    obtain ⟨ht,b,hb,hgood⟩ := ha
    refine ⟨ht.comp hu, (fun i => b.1 (u i), b.2), ?_, ih b hgood⟩
    exact congrArg (fun x : Pair ι => ((fun i => x.1 (u i)), x.2)) hb

theorem transfer56_t_mem {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA) :
    ((fun z : UpperHalfPlane => (actualX (z : ℂ))⁻¹),
      X * PowerSeries.map (Int.castRingHom ℂ) a.B) ∈
      ParamGerm.ring UpperHalfPlane.atImInfty
        (fun z : UpperHalfPlane => Periodic.qParam 1 (z : ℂ)) := by
  have h := curve50_t_mem a he
  rw [map_mul, PowerSeries.map_X] at h
  have hu : Tendsto (fun z : UpperHalfPlane => (z : ℂ))
      UpperHalfPlane.atImInfty (comap Complex.im atTop) :=
    UpperHalfPlane.tendsto_coe_atImInfty
  intro n
  have hr := transfer56_restrict hu n _ (h n)
  change Good _ _ n ((fun z : UpperHalfPlane => 1 / actualX (z : ℂ)),
    X * PowerSeries.map (Int.castRingHom ℂ) a.B) at hr
  simpa only [one_div] using hr

end Q494.Modular
