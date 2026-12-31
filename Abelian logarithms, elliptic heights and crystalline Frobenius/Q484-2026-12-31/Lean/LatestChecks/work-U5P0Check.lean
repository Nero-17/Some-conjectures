import Q484.PositiveSection.RegisterPhysical
open Q484.PositiveSection Q484.Corners Q484.Stopping
open scoped Classical
example {κ κ' : Type} [Fintype κ] [Fintype κ'] (Nn : ℕ)
    (S : AddSubgroup (κ → ZMod Nn)) (e : κ' ≃ κ) :
    (↑(S.map (targetEquiv Nn e).toAddMonoidHom) : Set (κ' → ZMod Nn)) =
      (⇑(targetEquiv Nn e) '' (↑S : Set (κ → ZMod Nn))) := by
  exact AddSubgroup.coe_map (targetEquiv Nn e).toAddMonoidHom S
