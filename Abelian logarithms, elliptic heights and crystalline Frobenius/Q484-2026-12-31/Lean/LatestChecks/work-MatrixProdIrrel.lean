import Q484.PositiveSection.RegisterPhysical
open Q484.PositiveSection
open scoped Classical
namespace Q484.PositiveSection
lemma matrixListProd_decidableEq_irrel {K X Ξ : Type} [Field K] [Fintype X]
    (d₁ d₂ : DecidableEq X) (Z : Ξ → Matrix X X K) (l : List Ξ) :
    @List.prod (Matrix X X K) _ (@Matrix.one X K d₁ _ _) (List.map Z l) =
      @List.prod (Matrix X X K) _ (@Matrix.one X K d₂ _ _) (List.map Z l) := by
  induction l with
  | nil =>
      have h : d₁ = d₂ := Subsingleton.elim _ _
      cases h
      rfl
  | cons z l ih =>
      simp only [List.map, List.prod_cons]
      rw [ih]
end Q484.PositiveSection
