import Q494.ModularPrincipalStep
import Q494.ModularPrincipalBound

namespace Q494
open Filter Polynomial
open scoped Topology

theorem principal_polynomial {α : Type*} [Nonempty α] {L : Filter α} {q f h : α → ℂ}
    (A : Subalgebra ℂ (α → ℂ))
    (hc : ∀ g ∈ A, Asymptotics.IsBigO L g (fun _ => (1 : ℂ)) → ∀ z w, g z = g w)
    (hq : Filter.Tendsto q L (𝓝 0)) (hnz : ∀ᶠ z in L, q z ≠ 0)
    (hf : f ∈ A) (hh : h ∈ A) (n : ℕ) (F H : ℂ → ℂ)
    (ha : AnalyticAt ℂ F 0) (hb : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (he : ∀ᶠ z in L, q z ^ n * f z = F (q z))
    (hhq : ∀ᶠ z in L, q z * h z = H (q z)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, f z = P.eval (h z) := by
  induction n generalizing f F with
  | zero =>
    obtain ⟨w⟩ := ‹Nonempty α›
    have hbound := principal_bounded hq ha (f := f) (by simpa only [pow_zero, one_mul] using he)
    exact ⟨C (f w), by simp, fun z => by rw [eval_C]; exact hc f hf hbound z w⟩
  | succ n ih =>
    let g : α → ℂ := f - algebraMap ℂ (α → ℂ) (F 0) * h^(n+1)
    have hg : g ∈ A := A.sub_mem hf (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hh _))
    have han : AnalyticAt ℂ (fun x => F x - F 0 * H x^(n+1)) 0 :=
      ha.sub (analyticAt_const.mul (hb.pow _))
    obtain ⟨G,hG,hdiv⟩ := principal_divide _ han (by simp [h1])
    have he' : ∀ᶠ z in L, q z ^ n * g z = G (q z) := by
      filter_upwards [hnz, he, hhq, hq.eventually hdiv] with z hz hF hH hD
      apply mul_left_cancel₀ hz
      change F (q z) - F 0 * H (q z)^(n+1) = _ at hD
      rw [← hD, ← hF, ← hH]
      change q z * (q z ^ n * (f z - F 0 * h z^(n+1))) = _
      ring
    obtain ⟨P,hP,hval⟩ := ih (f := g) (F := G) hg hG he'
    refine ⟨P + C (F 0) * X^(n+1), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (natDegree_mul_le.trans (by simp))
    · intro z
      have hv := hval z
      change f z - F 0 * h z^(n+1) = P.eval (h z) at hv
      rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, ← hv]
      ring

end Q494
