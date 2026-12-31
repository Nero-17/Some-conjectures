import Q484.PositiveSection.RegisterPhysical
open scoped Classical
example {X K : Type} [Field K] [Fintype X] (d₁ d₂ : DecidableEq X) :
    @One.one (Matrix X X K) (@Matrix.one X K d₁ _ _) =
      @One.one (Matrix X X K) (@Matrix.one X K d₂ _ _) := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  cases h
  rfl
