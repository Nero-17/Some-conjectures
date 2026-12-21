import Q494.SchwarzFinal
import Q494.SchwarzReverse
import Q494.SchwarzExpansion
import Q494.ModularPrincipal

namespace Q494
open PowerSeries Filter
open scoped Topology

variable {α L : Type*} [Field L] [CharZero L]

structure SchwarzExpansion {A : Subalgebra ℂ (α → ℂ)} (f x : A)
    (ι : PowerSeries ℂ →+* L) (t value : L) where
  φ : A →+* L
  constants : ∀ a, φ (algebraMap ℂ A a) = ι (C a)
  coord : φ x = t⁻¹
  function_eq : φ f = (t⁻¹)^4 * value

structure SchwarzUniformizer {A : Subalgebra ℂ (α → ℂ)} (f x : A)
    (ι : PowerSeries ℂ →+* L) (t : L) where
  D : L →+ L
  E : L →+ L
  mulD : ∀ a b, D (a*b) = D a*b+a*D b
  mulE : ∀ a b, E (a*b) = E a*b+a*E b
  compat : ∀ g, D (ι g) = ι (derivative ℂ g)
  chain : ∀ a, D a = D t * E a
  Z : PowerSeries ℂ
  regular : coeff 1 Z ≠ 0
  expansion : SchwarzExpansion f x ι t
    (schwarzMob E (ι Z) * (t*(1-12*t-64*t^2))^2)

theorem schwarz_descent [Nonempty α] {l : Filter α} {q : α → ℂ}
    (A : Subalgebra ℂ (α → ℂ)) (f x : A) (ι : PowerSeries ℂ →+* L)
    (hc : ∀ g ∈ A, Asymptotics.IsBigO l g (fun _ => (1 : ℂ)) → ∀ z w, g z = g w)
    (hq : Tendsto q l (𝓝 0)) (hnz : ∀ᶠ z in l, q z ≠ 0)
    (F H : ℂ → ℂ) (ha : AnalyticAt ℂ F 0) (hb : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (he : ∀ᶠ z in l, q z ^ 4 * f.val z = F (q z))
    (hhq : ∀ᶠ z in l, q z * x.val z = H (q z)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧
      ∀ t value : L, t ≠ 0 → SchwarzExpansion f x ι t value →
        value = P.eval₂ (ι.comp C) t := by
  obtain ⟨Q,hQ,hf⟩ := principal_polynomial A hc hq hnz f.property x.property 4
    F H ha hb h1 he hhq
  obtain ⟨P,hP,rev⟩ := schwarz_reverse (ι.comp C) Q hQ
  refine ⟨P,hP,?_⟩
  intro t value ht c
  have eq := schwarz_expansion A f x Q hf c.φ (ι.comp C) c.constants
  rw [c.coord, c.function_eq] at eq
  rw [rev t ht, ← eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

noncomputable def SchwarzUniformizer.toChart {A : Subalgebra ℂ (α → ℂ)}
    {f x : A} {ι : PowerSeries ℂ →+* L} {t : L}
    (c : SchwarzUniformizer f x ι t) (P : Polynomial ℂ)
    (hP : ∀ u value : L, u ≠ 0 → SchwarzExpansion f x ι u value →
      value = P.eval₂ (ι.comp C) u) : SchwarzChart ι P t := by
  have ht : t ≠ 0 := by
    intro h
    subst t
    have bad := c.chain (ι X)
    rw [map_zero, zero_mul, c.compat] at bad
    simp at bad
  exact ⟨c.D,c.E,c.mulD,c.mulE,c.compat,c.chain,c.Z,c.regular,hP t _ ht c.expansion⟩

end Q494
