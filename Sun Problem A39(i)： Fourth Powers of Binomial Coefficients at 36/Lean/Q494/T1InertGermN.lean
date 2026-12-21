import Q494.LocalParamGerm
import Q494.T1InertSpecialize

namespace Q494.ParamGerm

open Modular

theorem inert_N_mem {ι : Type} {l : Filter ι} {z : ι → ℂ}
    (p : ℕ) (B u : PowerSeries ℤ) (Θ t N : ι → ℂ)
    (hΘ : (Θ, PowerSeries.map (Int.castRingHom ℂ) B) ∈ ring l z)
    (ht : (t, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈ ring l z)
    (hN : ∀ i, N i = Θ i ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t i)) :
    (N, PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) ∈ ring l z := by
  let a : ring l z := ⟨_, hΘ⟩
  let b : ring l z := ⟨_, ht⟩
  let c := a^(p-1) * inertFranelValue (3*(p-1)/4+1) b
  have he : (ring l z).subtype c = (N, PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) := by
    apply Prod.ext
    · funext i
      let g : ring l z →+* ℂ :=
        ((Pi.evalRingHom (fun _ : ι => ℂ) i).comp
          (RingHom.fst (ι → ℂ) (PowerSeries ℂ))).comp (ring l z).subtype
      change g (a^(p-1) * inertFranelValue (3*(p-1)/4+1) b) = N i
      rw [map_mul, map_pow, inertFranelValue_map]
      exact (hN i).symm
    · let g : ring l z →+* PowerSeries ℂ :=
        (RingHom.snd (ι → ℂ) (PowerSeries ℂ)).comp (ring l z).subtype
      change g (a^(p-1) * inertFranelValue (3*(p-1)/4+1) b) =
        PowerSeries.map (Int.castRingHom ℂ)
          (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))
      simp only [map_mul, map_pow, inertFranelValue_map]
      rw [← map_mul (PowerSeries.map (Int.castRingHom ℂ)) PowerSeries.X u]
      rfl
  rw [← he]
  exact c.property

open Filter Topology

theorem mem_of_eventually_zero {ι : Type} {l : Filter ι} {z : ι → ℂ}
    (f : ι → ℂ) (hf : ∀ᶠ i in l, f i = 0) (hz : ∀ i, z i ≠ 0) :
    (f, (0 : PowerSeries ℂ)) ∈ ring l z := by
  intro n
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    have hc : center (f, (0 : PowerSeries ℂ)) = 0 := by
      change PowerSeries.constantCoeff (0 : PowerSeries ℂ) = 0
      exact map_zero _
    refine ⟨?_, (fun i => f i / z i, (0 : PowerSeries ℂ)), ?_, ih _ ?_⟩
    · rw [hc]
      exact tendsto_const_nhds.congr' (show (fun _ : ι => (0 : ℂ)) =ᶠ[l] f from
        hf.mono fun i hi => hi.symm)
    · rw [hc, map_zero, zero_add]
      apply Prod.ext
      · funext i
        change f i = z i * (f i / z i)
        rw [mul_comm, div_mul_cancel₀ _ (hz i)]
      · change (0 : PowerSeries ℂ) = PowerSeries.X * 0
        rw [mul_zero]
    · filter_upwards [hf] with i hi
      exact (congrArg (fun x : ℂ => x / z i) hi).trans (zero_div _)

theorem inert_N_mem_eventually {ι : Type} {l : Filter ι} {z : ι → ℂ}
    (p : ℕ) (B u : PowerSeries ℤ) (Θ t N : ι → ℂ)
    (hΘ : (Θ, PowerSeries.map (Int.castRingHom ℂ) B) ∈ ring l z)
    (ht : (t, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈ ring l z)
    (hN : ∀ᶠ i in l, N i = Θ i ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t i))
    (hz : ∀ i, z i ≠ 0) :
    (N, PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) ∈ ring l z := by
  let F := fun i => Θ i ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t i)
  have hF := inert_N_mem p B u Θ t F hΘ ht (fun _ => rfl)
  have hd := mem_of_eventually_zero (l := l) (N-F)
    (hN.mono fun i hi => sub_eq_zero.mpr hi) hz
  have ha := (ring l z).add_mem hd hF
  change (N-F+F, 0 + PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) ∈ ring l z at ha
  rw [sub_add_cancel, zero_add] at ha
  exact ha

end Q494.ParamGerm
