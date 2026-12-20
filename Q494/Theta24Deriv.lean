import Q494.Theta24Analytic

open Filter Topology
noncomputable section
namespace Q494

def thetaDeriv (f : thetaAnalytic) : thetaAnalytic :=
  ⟨fun z => z * deriv f.val z, by
    have hf : AnalyticAt ℂ f.val 0 := f.property
    exact (analyticAt_id.mul hf.deriv)⟩

theorem thetaJet_of_eventuallyEq {f g : thetaAnalytic}
    (h : f.val =ᶠ[𝓝 0] g.val) : thetaJet f = thetaJet g := by
  let b : thetaAnalytic := ⟨fun z => (f.val z - g.val z) / z^19, by
    have he : (fun z => (0 : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => (f.val z - g.val z) / z^19) := by
      filter_upwards [h] with z hz
      simp [hz]
    exact (show AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0 from analyticAt_const).congr he⟩
  have eq : f - g = thetaQ^19 * b := by
    apply Subtype.ext
    funext z
    change f.val z - g.val z = z^19 * ((f.val z - g.val z) / z^19)
    by_cases hz : z = 0
    · simp [hz, h.self_of_nhds]
    · field_simp
  apply sub_eq_zero.mp
  rw [← map_sub, eq, map_mul, map_pow, thetaJet_nil, zero_mul]

private theorem thetaDiff (f : thetaAnalytic) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f.val z :=
  (show AnalyticAt ℂ f.val 0 from f.property).eventually_analyticAt.mono
    fun _ hz => hz.differentiableAt

theorem thetaDeriv_add (f g : thetaAnalytic) :
    thetaJet (thetaDeriv (f+g)) = thetaJet (thetaDeriv f) + thetaJet (thetaDeriv g) := by
  rw [← map_add]
  apply thetaJet_of_eventuallyEq
  filter_upwards [thetaDiff f, thetaDiff g] with z hf hg
  change z * deriv (f.val + g.val) z = z * deriv f.val z + z * deriv g.val z
  rw [deriv_add hf hg, mul_add]

theorem thetaDeriv_mul (f g : thetaAnalytic) :
    thetaJet (thetaDeriv (f*g)) =
      thetaJet (thetaDeriv f) * thetaJet g + thetaJet f * thetaJet (thetaDeriv g) := by
  rw [← map_mul, ← map_mul, ← map_add]
  apply thetaJet_of_eventuallyEq
  filter_upwards [thetaDiff f, thetaDiff g] with z hf hg
  change z * deriv (f.val * g.val) z =
    z * deriv f.val z * g.val z + f.val z * (z * deriv g.val z)
  rw [deriv_mul hf hg]
  ring

theorem thetaDeriv_q : thetaDeriv thetaQ = thetaQ := by
  apply Subtype.ext
  funext z
  change z * deriv (id : ℂ → ℂ) z = z
  simp

theorem thetaDeriv_const (c : ℂ) :
    thetaDeriv ⟨fun _ => c, analyticAt_const⟩ = 0 := by
  apply Subtype.ext
  funext z
  change z * deriv (fun _ : ℂ => c) z = 0
  simp

private theorem thetaDeriv_pow (n : ℕ) :
    thetaJet (thetaDeriv (thetaQ^n)) = n * thetaJet thetaQ ^ n := by
  induction n with
  | zero =>
    have h : thetaDeriv 1 = 0 := thetaDeriv_const 1
    simp [h]
  | succ n ih =>
    rw [pow_succ thetaQ n, thetaDeriv_mul, ih, thetaDeriv_q, map_pow thetaJet thetaQ n,
      pow_succ (thetaJet thetaQ) n, Nat.cast_succ n]
    ring

theorem thetaDeriv_congr {f g : thetaAnalytic} (h : thetaJet f = thetaJet g) :
    thetaJet (thetaDeriv f) = thetaJet (thetaDeriv g) := by
  obtain ⟨b, hb⟩ := thetaJet_factor h
  have eq : f = thetaQ^19 * b + g := by
    apply Subtype.ext
    funext z
    change f.val z = z^19 * b.val z + g.val z
    exact sub_eq_iff_eq_add.mp (hb z)
  rw [eq, thetaDeriv_add, thetaDeriv_mul, thetaDeriv_pow, map_pow, thetaJet_nil]
  simp

private theorem jetSurj : Function.Surjective thetaJet := Ideal.Quotient.mk_surjective

private def jetD (x : ThetaJet) := thetaJet (thetaDeriv (jetSurj x).choose)

private theorem jetD_apply (f : thetaAnalytic) : jetD (thetaJet f) = thetaJet (thetaDeriv f) :=
  thetaDeriv_congr (jetSurj (thetaJet f)).choose_spec

def thetaJetDeriv : ThetaJet →+ ThetaJet where
  toFun := jetD
  map_zero' := by
    have h : thetaDeriv 0 = 0 := thetaDeriv_const 0
    rw [← map_zero thetaJet, jetD_apply, h]
  map_add' := by
    intro x y
    obtain ⟨f, rfl⟩ := jetSurj x
    obtain ⟨g, rfl⟩ := jetSurj y
    rw [← map_add, jetD_apply, jetD_apply, jetD_apply, thetaDeriv_add]

theorem thetaJetDeriv_apply (f : thetaAnalytic) :
    thetaJetDeriv (thetaJet f) = thetaJet (thetaDeriv f) := jetD_apply f

theorem thetaJetDeriv_mul (u v : ThetaJet) :
    thetaJetDeriv (u*v) = thetaJetDeriv u * v + u * thetaJetDeriv v := by
  obtain ⟨f, rfl⟩ := jetSurj u
  obtain ⟨g, rfl⟩ := jetSurj v
  rw [← map_mul, thetaJetDeriv_apply, thetaJetDeriv_apply, thetaJetDeriv_apply,
    thetaDeriv_mul]

theorem thetaJetDeriv_q : thetaJetDeriv (thetaJet thetaQ) = thetaJet thetaQ := by
  rw [thetaJetDeriv_apply, thetaDeriv_q]

theorem thetaJetDeriv_const (c : ℂ) :
    thetaJetDeriv (thetaJet ⟨fun _ => c, analyticAt_const⟩) = 0 := by
  rw [thetaJetDeriv_apply, thetaDeriv_const, map_zero]

end Q494
