import Q494.T1CMMatrix
import Q494.ModularKernel
import Q494.ModularSlash

namespace Q494.Modular

def hecke (p : ℕ) : Option (ZMod p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(p : ℤ),0;0,1]
  | some j => !![1,(j.val : ℤ);0,(p : ℤ)]

private theorem hecke_det (p : ℕ) (i : Option (ZMod p)) : (hecke p i).det = p := by
  cases i <;> simp [hecke, Matrix.det_fin_two]

private theorem strip {p g x : ℤ} (hp : Prime p) (hn : ¬ p ∣ g)
    (h : g ∣ p*x) : g ∣ x := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := (hp.dvd_or_dvd (show p ∣ g*w from ⟨x, hw.symm⟩)).resolve_left hn
  exact ⟨v, mul_left_cancel₀ hp.ne_zero (by rw [hw,hv]; ring)⟩

private theorem level {p : ℕ} (hp : Prime (p : ℤ)) (hn : ¬ (p : ℤ) ∣ 10)
    {g : ℤ} (hg : g ∣ 10) {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hm : InW10 g M) (i j : Option (ZMod p)) (e : hecke p i * M = N * hecke p j) :
    InW10 g N := by
  have det := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, hecke_det, hecke_det, hm.1, mul_comm (N.det)] at det
  refine ⟨(mul_left_cancel₀ hp.ne_zero det).symm, ?_⟩
  have ng : ¬ (p : ℤ) ∣ g := fun h => hn (dvd_trans h hg)
  have ea := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) e
  have ec := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 0) e
  have ed := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 1) e
  obtain ⟨_,ha,hd,hc⟩ := hm
  cases i <;> cases j <;>
    simp [hecke, Matrix.mul_apply, Fin.sum_univ_two] at ea ec ed
  · rw [mul_comm (N 0 0)] at ea
    rw [mul_comm (N 1 0)] at ec
    refine ⟨strip hp ng ?_, ?_, strip hp hn ?_⟩
    · rw [← ea]
      exact dvd_mul_of_dvd_right ha _
    · rw [← ed]
      exact hd
    · rw [← ec]
      exact hc
  · rw [mul_comm (N 1 1)] at ed
    have hcn : 10 ∣ N 1 0 := by rw [← ec]; exact hc
    refine ⟨by rw [← ea]; exact dvd_mul_of_dvd_right ha _, strip hp ng ?_, hcn⟩
    rw [ed] at hd
    exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_trans hg hcn) _)).mp hd
  · rw [mul_comm (N 0 0)] at ea
    rw [mul_comm (N 1 0)] at ec
    refine ⟨strip hp ng ?_, ?_, strip hp hn ?_⟩
    · rw [← ea]
      exact dvd_add ha (dvd_mul_of_dvd_right (dvd_trans hg hc) _)
    · rw [← ed]
      exact dvd_mul_of_dvd_right hd _
    · rw [← ec]
      exact dvd_mul_of_dvd_right hc _
  · have hcn : 10 ∣ N 1 0 := by rw [← ec]; exact dvd_mul_of_dvd_right hc _
    refine ⟨?_, strip hp ng ?_, hcn⟩
    · rw [← ea]
      exact dvd_add ha (dvd_mul_of_dvd_right (dvd_trans hg hc) _)
    · rw [mul_comm (N 1 1)] at ed
      have h := dvd_mul_of_dvd_right hd (p : ℤ)
      rw [ed] at h
      exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_trans hg hcn) _)).mp h

private theorem factor {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) ℤ)
    (j : Option (ZMod p))
    (h : ∀ x y, repKernel j x y → ∀ k : Fin 2,
       (A k 0 : ZMod p)*x + (A k 1 : ZMod p)*y = 0) :
    ∃ N, A = N * hecke p j := by
  cases j with
  | none =>
    have dv (k : Fin 2) : (p : ℤ) ∣ A k 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simpa using h 1 0 rfl k
    choose b hb using dv
    refine ⟨fun k l => if l = 0 then b k else A k 1, ?_⟩
    ext k l
    fin_cases l <;> simp [hecke, Matrix.mul_apply, Fin.sum_univ_two, hb, mul_comm]
  | some j =>
    have dv (k : Fin 2) : (p : ℤ) ∣ A k 1 - A k 0 * (j.val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have e := h (-j) 1 (by simp [repKernel]) k
      simp
      linear_combination e
    choose b hb using dv
    refine ⟨fun k l => if l = 0 then A k 0 else b k, ?_⟩
    ext k l
    fin_cases l <;> simp [hecke, Matrix.mul_apply, Fin.sum_univ_two]
    have eq := hb k
    simp at eq
    linear_combination eq

theorem hecke_permutation {p : ℕ} [hp : Fact p.Prime] (hn : ¬ (p : ℤ) ∣ 10)
    {g : ℤ} (hg : g ∣ 10) {M : Matrix (Fin 2) (Fin 2) ℤ} (hm : InW10 g M) :
    ∃ σ : Equiv.Perm (Option (ZMod p)), ∀ i, ∃ N, InW10 g N ∧
      hecke p i * M = N * hecke p (σ i) := by
  have hd : (M 0 0 : ZMod p) * M 1 1 - (M 0 1 : ZMod p) * M 1 0 ≠ 0 := by
    have e : (M.det : ZMod p) ≠ 0 := by
      rw [hm.1]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (fun h => hn (dvd_trans h hg))
    simpa [Matrix.det_fin_two] using e
  obtain ⟨σ, hσ, _⟩ := kernelPermutation _ _ _ _ hd
  refine ⟨σ, fun i => ?_⟩
  have hk : ∀ x y, repKernel (σ i) x y → ∀ k : Fin 2,
      ((hecke p i * M) k 0 : ZMod p)*x + ((hecke p i * M) k 1 : ZMod p)*y = 0 := by
    intro x y h k
    have e := (hσ i x y).mp h
    cases i <;> fin_cases k <;>
      simp [hecke, Matrix.mul_apply, Fin.sum_univ_two, repKernel] at e ⊢ <;>
      linear_combination e
  obtain ⟨N,e⟩ := factor _ _ hk
  exact ⟨N, level (Nat.prime_iff_prime_int.mp hp.out) hn hg hm i (σ i) e, e⟩

theorem hecke_row_ne {p : ℕ} [hp : Fact p.Prime] (i : Option (ZMod p)) (z : ℂ) :
    rowValue (hecke p i) 1 z ≠ 0 := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  cases i <;> simp [rowValue, hecke, hn]

theorem hecke_trace_invariant {p : ℕ} [Fact p.Prime] (hn : ¬ (p : ℤ) ∣ 10)
    {g : ℤ} (hg : g ∣ 10) (hg0 : g ≠ 0) {M : IntMat} (hm : InW10 g M)
    (H : ℂ → ℂ) (z s : ℂ) (hs : s ≠ 0) (hz : rowValue M 1 z ≠ 0)
    (ha : slashTwo H M z = s * H z)
    (hb : ∀ W, InW10 g W → ∀ i, slashTwo H W (fracAct (hecke p i) z) =
      s * H (fracAct (hecke p i) z)) :
    (∑ i, traceRoot p H (hecke p i) (fracAct M z)) =
      ∑ i, traceRoot p H (hecke p i) z := by
  obtain ⟨σ,hσ⟩ := hecke_permutation (p := p) hn hg hm
  apply trace_permutation σ
  intro i
  obtain ⟨W,hw,e⟩ := hσ i
  exact traceRoot_transform p H M _ W _ z s hz (by rw [hm.1]; exact hg0)
    (hecke_row_ne _ z) hs e ha (hb W hw _)

end Q494.Modular

