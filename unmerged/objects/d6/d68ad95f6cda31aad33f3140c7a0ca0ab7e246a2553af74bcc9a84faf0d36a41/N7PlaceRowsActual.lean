import Q484.HeightFull.N7PlaceFamilyCost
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
theorem n7PlaceRowsActual {c₀ g₂ : L}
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
    ∀ (V : Type) (left : Finset (Multiplicative (Fin d → ZMod N)))
      (addr₁ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (right : V → Finset (Multiplicative (Fin d → ZMod N)))
      (addr₂ : V → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (same : ∀ v, left.map addr₁.toEmbedding = (right v).map (addr₂ v).toEmbedding)
    (weight cost : V → Multiplicative (Fin d → ZMod N) → ℝ) (bound : V → ℝ)
    (nonneg : ∀ v y, 0 ≤ weight v y)
    (pointwise : ∀ v x, x ∈ left → addr₁ x ∉ except u → cost v (addr₁ x) ≤ bound v),
      let rows := left.map addr₁.toEmbedding
      let lost := rows ∩ except u
      let retained := rows \ except u
      let total := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val) * cost v (addr₂ v z.val)
      let mass := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val)
      lost.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      retained.card + lost.card = left.card ∧
      (∀ v z, z ∈ right v → addr₂ v z ∉ except u → cost v (addr₂ v z) ≤ bound v) ∧
      (∀ v, total v ≤ bound v * mass v) ∧
      (∀ places : Finset V, (∑ v ∈ places, total v) ≤ ∑ v ∈ places, bound v * mass v) ∧
      ∀ v, retained.card + lost.card = (right v).card ∧
      ∀ y ∈ retained, addr₁.symm y ∈ left ∧ (addr₂ v).symm y ∈ right v ∧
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
  obtain ⟨r,hr⟩ := n7PlaceFamilyCost data root β row col idx (R:=R) ok keep except hnum hkeep nonzero hzeroRows norm
  refine ⟨r,fun u => ⟨(hr u).1,?_⟩⟩
  intro V left addr₁ right addr₂ same weight cost bound nonneg pointwise rows lost retained total mass
  obtain ⟨budget,hleft,_,_,hall⟩ := (hr u).2 V left addr₁ right addr₂ same
    weight cost (fun v => max (bound v) 0) nonneg (by
      intro v
      have hm : 0 ≤ ∑ x : {x // x ∈ left ∧ addr₁ x ∉ except u}, weight v (addr₁ x.val) :=
        Finset.sum_nonneg fun _ _ => nonneg v _
      rcases hm.eq_or_lt with hz | hp
      · rw [← hz,div_zero]
        exact le_max_right _ _
      · apply (div_le_iff₀ hp).mpr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro x _
        rw [mul_comm (max (bound v) 0)]
        exact mul_le_mul_of_nonneg_left
          ((pointwise v x.val x.property.1 x.property.2).trans (le_max_left _ _)) (nonneg v _))
  have rowBound (v : V) (z : Multiplicative (Fin d → ZMod N)) (hz : z ∈ right v)
      (hout : addr₂ v z ∉ except u) : cost v (addr₂ v z) ≤ bound v := by
    have hy : addr₂ v z ∈ retained := by
      refine Finset.mem_sdiff.mpr ⟨?_,hout⟩
      unfold rows
      rw [same v]
      exact Finset.mem_map.mpr ⟨z,hz,rfl⟩
    have hleftRow := ((hall v).2 _ hy).1
    have h := pointwise v (addr₁.symm (addr₂ v z)) hleftRow (by simpa using hout)
    simpa only [Equiv.apply_symm_apply] using h
  have result (v : V) : total v ≤ bound v * mass v := by
    unfold total mass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro z _
    rw [mul_comm (bound v)]
    exact mul_le_mul_of_nonneg_left (rowBound v z.val z.property.1 z.property.2) (nonneg v _)
  exact ⟨budget,hleft,rowBound,result,fun places => Finset.sum_le_sum fun v _ => result v,hall⟩
#print axioms n7PlaceRowsActual
end Q484.HeightFull
