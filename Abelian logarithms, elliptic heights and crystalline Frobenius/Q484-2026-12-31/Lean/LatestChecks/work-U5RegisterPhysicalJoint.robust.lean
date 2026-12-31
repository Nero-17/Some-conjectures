import Q484.PositiveSection.RegisterPhysical
namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 40000
set_option pp.maxSteps 1500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {I K : Type} [Field K] [NumberField K] {k n m₀ d₀ g cc aux r m : ℕ}
    [NeZero (m₀^k)]
    {F E V : Type} [Field F] [Algebra F K] [AddCommGroup E] [DistribMulAction (K ≃ₐ[F] K) E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod (m₀^k)) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, (m₀^k) • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : (K ≃ₐ[F] K), g • ((m₀^k) • Q) = (m₀^k) • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

theorem u5RegisterPhysicalJoint {B : ℝ}
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (hDM : ∀ a, D a * shiftBasisMatrix (flattenShift n) period t mark = 1)
    (hM : ∀ i j, ‖shiftBasisMatrix (flattenShift n) period t mark i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (atWord : RegisterPhysicalWords m₀ k d₀ g cc n)
    (atPhys : physicalInput k (Fintype.card (Fin 1 × Letter (Fin n))) d₀ m₀ aux B)
    (atBound : RegisterBound (Fintype.card (Fin 1 × Letter (Fin n))) d₀ m₀ B)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ : K →+* ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : (K ≃ₐ[F] K) → K →+* ℂ)
    (hz : ζ^(m₀^k) = 1) (hζ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / (m₀^k:ℕ)))
    (hm : 0 < m) (hR : 1 ≤ smoothR m₀) (bad : ℕ)
    (hb : bad * ⌊smoothR m₀⌋₊^40 ≤ 2 * Fintype.card (FullGrid (Fin n) (m₀^k))) :
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(cutoff/4)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let e := targetWord k (flattenShift n)
    let slot := fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let Y := JetIndex d J × FullGrid (Fin n) N
    let Λ := Ξ × (Fin k × β)
    let budget := (m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ)
    0 < J →
    ∀ (raw : Λ → Matrix Y Y K) (U₀ : Matrix Y Y K),
      registerBoxes label hi ho Q hf period t mark m₀ L S τ ζ slot J side R P Wmax ψ raw →
      (∀ w, ∀ σ : K ≃ₐ[F] K, ∃ M₀ E₀ : Matrix Y Y ℂ,
        (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (N := N) (flattenShift n) period t mark
            (fun i => -towerShift slot m₀ w.1 (idx.symm (w.2.1,w.2.2,i)))
            (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
        M₀.rank ≤ bad * (jetIndices d J).card ∧ ∀ y x, ‖E₀ y x‖ ≤ ε) →
      ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card Y * (2*(cc:ℝ)) →
      (∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option Λ)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U₀)
          digits budget ((2:ℝ)^budget))) →
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(cutoff/8)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let X := Subtype P₀ × ((RetainedBox F₁ m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧
    ∃ A : Ξ → Matrix X X K,
    (∀ g₀ : (K ≃ₐ[F] K),
      let Sg := S.map (globalOrdered label hi ho Q hf k g₀).toAddEquiv.toAddMonoidHom
      BoxStageInput (m := m₀) (J := L) (J₀ := J) (G := G) (k := r)
        e Sg P₀ (ψ g₀) M h side ⌈R⌉₊ ((2:ℝ)^(-3*P)) A Wmax) ∧
    (Fintype.card X ≤ 2^(auxU k m₀/2) →
    (∀ a : ℕ, d₀+2+(62*(g+1)+4) ≤ a →
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits budget ((2:ℝ)^budget)) ∧
        ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧
          (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
            ∀ i k, IdealClears den (((digits t j).map (fun z => A z * corr)).prod i k)) ∧
          (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
            ∀ (σ : K →+* ℂ) i k, ‖σ (((digits t j).map (fun z => A z * corr)).prod i k)‖ ≤ (2:ℝ)^budget) ∧
          normalizedLogNorm den ≤ budget * Real.log 2) ∧
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal)) := by
  intro β R J N L cutoff ε d e slot Ξ Y Λ budget hJ raw U₀ boxes approx hU hw
  have result := registerPhysical (m₀ := m₀) (k := k) label hi ho Q hf period t mark
    D hDM hM hD atWord atPhys atBound idx coord active S τ ζ side P Wmax ψ
    hz hζ hm hR bad hb hJ raw U₀ boxes approx hU hw
  intro β' R' J' N' L' cutoff' δ d' G e' Ξ' P₂ F₁ M h q hq P₀ X
  obtain ⟨χ₀, hinj, A, shared, run⟩ := result
  refine ⟨χ₀, hinj, A, shared, ?_⟩
  intro hcard
  obtain ⟨words, physical⟩ := run hcard
  refine ⟨?_, physical⟩
  intro a ha budget'
  obtain ⟨corr, rank, sizes⟩ := words a ha
  refine ⟨corr, rank, ?_⟩
  intro n' l' x digits hlen
  obtain ⟨size⟩ := sizes (n' := n') (l' := l') x digits hlen
  have size' : WordSize (n := n') (l := l') x (fun i => A i * corr) digits budget' ((2 : ℝ)^budget') := by
    simpa [budget', AddSubgroup.coe_map] using size
  let d₂ : DecidableEq X := Classical.decEq X
  let d₃ : DecidableEq X := by dsimp [X]; exact instDecidableEqProd
  let one₂ : One (Matrix X X K) := @Matrix.one X K d₂ _ _
  let one₃ : One (Matrix X X K) := @Matrix.one X K d₃ _ _
  have hmatrix : ∀ d₁ d₂ : DecidableEq X,
      @One.one (Matrix X X K) (@Matrix.one X K d₁ _ _) =
        @One.one (Matrix X X K) (@Matrix.one X K d₂ _ _) := by
    intro d₁ d₂
    have h : d₁ = d₂ := Subsingleton.elim _ _
    cases h
    rfl
  have hone : @One.one (Matrix X X K) one₂ = @One.one (Matrix X X K) one₃ := hmatrix d₂ d₃
  have hprod (l : List (I × ((Fin k → ℤ) ⊕ Finset (Fin k)))) :
      @List.prod (Matrix X X K) _ one₂ (List.map (fun z => A z * corr) l) =
      @List.prod (Matrix X X K) _ one₃ (List.map (fun z => A z * corr) l) := by
    induction l with
    | nil => exact hone
    | cons z l ih =>
        simp only [List.map, List.prod_cons]
        rw [ih]
  obtain ⟨den, hden, hclear, hnorm, hlog⟩ := size'.bounds
  refine ⟨⟨size'⟩, ⟨den, hden, ?_, ?_, hlog⟩⟩
  · intro a j hj i k₁
    have hc := hclear a j hj i k₁
    change IdealClears den (@List.prod (Matrix X X K) _ one₂ (List.map (fun z => A z * corr) (digits a j)) i k₁) at hc
    change IdealClears den (@List.prod (Matrix X X K) _ one₃ (List.map (fun z => A z * corr) (digits a j)) i k₁)
    rw [hprod] at hc
    exact hc
  · intro a j hj σ i k₁
    have hc := hnorm a j hj σ i k₁
    change ‖σ (@List.prod (Matrix X X K) _ one₂ (List.map (fun z => A z * corr) (digits a j)) i k₁)‖ ≤ budget' at hc
    change ‖σ (@List.prod (Matrix X X K) _ one₃ (List.map (fun z => A z * corr) (digits a j)) i k₁)‖ ≤ budget'
    rw [hprod] at hc
    exact hc

end
end Q484.PositiveSection


