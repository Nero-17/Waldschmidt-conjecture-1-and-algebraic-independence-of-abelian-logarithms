import Q484.HeightFull.N6DeleteHallRows
import Q484.HeightFull.Rank61AllComplexData
import Q484.HeightFull.Rank61SingleTransport
import Q484.HeightFull.Rank61UseSingle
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
open Q484.Scales Q484.Criterion Filter Finset
variable {I : Type} [LinearOrder I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx₁ : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
theorem n6HallMatrix {c₀ g₂ : L}
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c₀ g₂)
    (hall :     ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap L F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
      let w := ((π t).toAdd ∘ e₁.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M =
        singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
          (singleTransport row col F).map (eval₂Hom ρ.toRingHom x)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I)),
    let keep := fun z : Multiplicative (Fin d₀ → ZMod N) =>
      ∀ i, chosenGeneratorBase β (z.toAdd ∘ idx.symm) i ≠ 0
    let π := idx₁.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    ∀ {F : Type} [Field F] [NumberField F] [Algebra L F]
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (row col : PairIndex I → I),
    ∃ (exc : Finset Y) (r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N)), let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))

    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      (∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap L F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M =
        singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
          (singleTransport row col F).map (eval₂Hom ρ.toRingHom x)) ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π) ∧
        ∀ (perm₀ : Equiv.Perm Y) (t : Y), perm₀ t = y →
          ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (ρ : F →ₐ[ℚ] ℂ),
          let w := ((perm₀ t).toAdd ∘ idx₁.symm) ∘ collapseCol
          let w' := chosenBasisChange β β' (r ρ) w
          (∀ i, chosenGeneratorBase β' w' i ≠ 0) ∧
          (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
            Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
              (2 * Real.pi * Complex.I / (N:ℂ)))) := by
  filter_upwards [n6DeleteHallRows (K:=K) idx₁] with m rows
  intro k hk nz N G B _ _ P Q hQ basis β base mark proj Y d₀ idx keep π ok F _ _ _ root row col
  obtain ⟨exc,extra,total,valid⟩ := rows k hk P Q hQ basis β base mark proj idx
  obtain ⟨r,hr⟩ := hall root β row col
  refine ⟨exc,r,extra,total,?_,?_⟩
  · intro ρ
    obtain ⟨hτ,hv,dt,_,matrix⟩ := hr ρ
    exact ⟨hτ,hv,dt,matrix⟩
  intro y hy
  obtain ⟨good,hrow,all⟩ := valid y hy
  refine ⟨good,hrow,?_⟩
  intro perm₀ t ht β' ρ w w'
  obtain ⟨hτ,_,_,transport,_⟩ := hr ρ
  exact ⟨all perm₀ t ht β' (r ρ),(transport idx₁ perm₀ β' t).2.2⟩
#print axioms n6HallMatrix
end Q484.HeightFull


