import Q484.HeightFull.N7FamilyJointHall
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
theorem n7FamilyRetainedEquiv {c₀ g₂ : L}
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c₀ g₂)
    :
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∀ {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
      {U₀ : Type} {R : ℝ}
      (ok : (Fin d → ZMod N) → Prop)
      (keep : Multiplicative (Fin d → ZMod N) → Prop)
      (except : U₀ → Finset (Multiplicative (Fin d → ZMod N)))
      (hnum : ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)))
      (hkeep : ∀ u y, y ∉ except u → ok y.toAdd ∧ keep y),
    ∀ (nonzero : (Fin d → ZMod N) → Prop) (hzeroRows : ∀ z, ok z → nonzero z),
    ∀ (norm : ∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
    ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    ∀ (left right : Finset (Multiplicative (Fin d → ZMod N)))
      (addr₁ addr₂ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (same : left.map addr₁.toEmbedding = right.map addr₂.toEmbedding),
      let rows := left.map addr₁.toEmbedding
      let lost := rows ∩ except u
      let retained := rows \ except u
      lost.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      retained.card + lost.card = left.card ∧
      retained.card + lost.card = right.card ∧
      (∃ eRows : {x // x ∈ left ∧ addr₁ x ∉ except u} ≃
          {z // z ∈ right ∧ addr₂ z ∉ except u},
        (∀ x, addr₂ (eRows x).val = addr₁ x.val) ∧
        (∀ z, addr₁ (eRows.symm z).val = addr₂ z.val) ∧
        (∀ x : {x // x ∈ left ∧ addr₁ x ∉ except u}, addr₁ x.val ∈ retained) ∧
        (∀ z : {z // z ∈ right ∧ addr₂ z ∉ except u}, addr₂ z.val ∈ retained)) ∧
      ∀ y ∈ retained, addr₁.symm y ∈ left ∧ addr₂.symm y ∈ right ∧
      let w := y.toAdd ∘ idx.symm
      (ok y.toAdd ∧ keep y) ∧ nonzero y.toAdd ∧
      let marked : (F →ₐ[ℚ] ℂ) → (killedBy N B ≃+ ZMod N × ZMod N) → Prop := fun ρ β' =>
        let σ := ρ.toRingHom.comp (algebraMap L F)
        letI := σ.toAlgebra
        let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
        ∃ hτ : U.det ≠ 0,
        let Ω := canonicalFrame U hτ
        (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
        U.det = twistTau ∧
        let w' := chosenBasisChange β β' (r ρ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        (∀ i, chosenGeneratorBase β' w' i ≠ 0 ↔ chosenGeneratorBase β w i ≠ 0) ∧
        (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
        ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
        twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
          samplePeriodMatrix I (PairIndex I) U *
            (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x)
      ∀ (ρ₁ ρ₂ : F →ₐ[ℚ] ℂ) (β₁ β₂ : killedBy N B ≃+ ZMod N × ZMod N),
        marked ρ₁ β₁ ∧ marked ρ₂ β₂ ∧
        ∀ i, chosenGeneratorBase β₁ (chosenBasisChange β β₁ (r ρ₁) w) i ≠ 0 ↔
          chosenGeneratorBase β₂ (chosenBasisChange β β₂ (r ρ₂) w) i ≠ 0 := by
  intro F B I _ _ _ _ _ _ _ _ _ N _ root β row col d idx U₀ R ok keep except hnum hkeep nonzero hzeroRows norm
  obtain ⟨r,hr⟩ := n7FamilyJointHall data root β row col idx (R:=R) ok keep except hnum hkeep nonzero hzeroRows norm
  refine ⟨r,fun u => ⟨(hr u).1,?_⟩⟩
  intro left right addr₁ addr₂ same rows lost retained
  obtain ⟨budget,h₁,h₂,both⟩ := (hr u).2 left right addr₁ addr₂ same
  refine ⟨budget,h₁,h₂,?_,both⟩
  have leftMem (x : {x // x ∈ left ∧ addr₁ x ∉ except u}) : addr₁ x.val ∈ retained :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨x.val,x.property.1,rfl⟩,x.property.2⟩
  have rightMem (z : {z // z ∈ right ∧ addr₂ z ∉ except u}) : addr₂ z.val ∈ retained := by
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,z.property.2⟩
    unfold rows
    rw [same]
    exact Finset.mem_map.mpr ⟨z.val,z.property.1,rfl⟩
  let eRows : {x // x ∈ left ∧ addr₁ x ∉ except u} ≃
      {z // z ∈ right ∧ addr₂ z ∉ except u} :=
    { toFun := fun x => ⟨addr₂.symm (addr₁ x.val),(both _ (leftMem x)).2.1,by
        rw [Equiv.apply_symm_apply]
        exact x.property.2⟩
      invFun := fun z => ⟨addr₁.symm (addr₂ z.val),(both _ (rightMem z)).1,by
        rw [Equiv.apply_symm_apply]
        exact z.property.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact (congrArg addr₁.symm (addr₂.apply_symm_apply (addr₁ x.val))).trans
          (addr₁.symm_apply_apply x.val)
      right_inv := by
        intro z
        apply Subtype.ext
        exact (congrArg addr₂.symm (addr₁.apply_symm_apply (addr₂ z.val))).trans
          (addr₂.symm_apply_apply z.val) }
  exact ⟨eRows,fun x => addr₂.apply_symm_apply (addr₁ x.val),
    fun z => addr₁.apply_symm_apply (addr₂ z.val),leftMem,rightMem⟩
#print axioms n7FamilyRetainedEquiv
end Q484.HeightFull
