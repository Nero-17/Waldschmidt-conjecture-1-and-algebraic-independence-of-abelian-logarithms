import Q484.HeightFull.N7SingleHallRaw
import Q484.HeightFull.N6DeleteHallRaw
import Q484.HeightFull.N6HallMatrix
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
open WeierstrassCurve.Affine NumberField Q484.Height.ComplexFactor Q484.Height.MarkedUnit
open Q484.Smooth Q484.Mixed Q484.Readout Q484.CrystalFull Q484.Height.SigmaPeriods Q484.PositiveSection
local notation "WindowLabels" => (upperMarks (I:=I))
attribute [local instance] modeLabelsFintype
set_option maxRecDepth 16000
set_option synthInstance.maxSize 8192
theorem n7SingleJointGood {c₀ gArch : L}
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c₀ gArch)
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
    ∀ {K F Z : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [Algebra L F]
      [AddCommGroup Z] (V : ManyNodeVectorModel K) (g₂ g₃ : K),
    let A := V.A.pointsOver F
    ∀ (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β₁ : killedBy N A ≃+ ZMod N × ZMod N)
      (base : I → Z →+ A) (mark : ∀ i, WindowLabels i → A)
      (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
      [hell : ((markedShort g₂ g₃).baseChange F).IsElliptic]
      (φ₁ : A →+ Point ((markedShort g₂ g₃).baseChange F)) (orig : I → V.A.points)
      (pv : Z →+ (I → V.E.ambientPoints F))
      {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
      (pr : ∀ i j, T i j →+ A) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
      (sec : ∀ i j, A → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
      (lift : ∀ i j, Z →+ T i j) {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
      (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let vec := ManyNodeVectorModel.vector V V β₁ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A) (b : Fin 2 → A) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    let root := fun i => ((roots i).val.toMul : F)
    let c₀ := fun i => (gridAffineX (markedShort g₂ g₃) (φ₁ (restrictPoints V.A.variety (fieldPointArrow K F) (orig i))))⁻¹
    let raw := fun y : Fin d₀ → ZMod N => rawPsiPoint
      (chosenGeneratorPoint idx (chosenTowerLabel V.E V.e β₁) (chosenTowerCoord V.E V.e V.s V.c V.k) root (Multiplicative.ofAdd y))
      c₀ (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
      (manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (rawWindowMoving (markedShort g₂ g₃) (fun z i => base i z) φ₁ vec) y)
      (manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (rawWindowTorus (markedShort g₂ g₃) mark φ₁ tor) y)
    let Y := Multiplicative (Fin d → ZMod N)
    let collapseIndex := idx₁.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (manyNodeDoubleGood (fun z i => base i z) mark)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    ∃ (exc : Finset Y) (r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N)), let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ collapseIndex))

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
      ∀ (left right : Equiv.Perm Y),
        let move := left.trans right.symm
        (∀ t, right (move t) = left t) ∧
        (∀ t, right (move t) ∉ exc ↔ left t ∉ exc) ∧
        ∀ t, left t ∉ exc →
        ∀ (perm₀ : Equiv.Perm Y) (u : Y), perm₀ u = left t →
        ∀ (β' : killedBy N A ≃+ ZMod N × ZMod N) (ρ : F →ₐ[ℚ] ℂ),
        let z := (perm₀ u).toAdd
        let w := (z ∘ idx₁.symm) ∘ collapseCol
        let w' := chosenBasisChange β₁ β' (r ρ) w
        (∀ j, ρ ((roots ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
        ∀ {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)] (axis : Sigma L₀ ≃ PairIndex I)
          (n₀ : ℕ) (tfield : I → K)
          (poly : MvPolynomial (Unit × P L₀) F) (a : Fin d → ℕ),
          let row := fun j : PairIndex I => j.val.1
          let col := fun j : PairIndex I => j.val.2
          let W := rank61SingleFields collapseIndex (rawPsiField n₀ (algebraMap K F g₂) (algebraMap K F ∘ tfield) row col idx)
          let pt := fun y : Fin d → ZMod N => if ok (y ∘ collapseIndex) then raw (y ∘ collapseIndex) else 0
          let jet := fun b : PsiGenerator I (PairIndex I) → F => letterCoeff poly
            (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval b)
              ((psiChartVar axis j).elim 1 MvPolynomial.X)) a
          (if (∀ i, chosenGeneratorBase β' w' i ≠ 0) then
            (if ok (z ∘ collapseIndex) then jet (pt z) else 0) else 0) = jet (raw ((left t).toAdd ∘ collapseIndex)) := by
  filter_upwards [n7SingleHallRaw idx₁ data hall] with m rows
  intro k hk nz N K F Z _ _ _ _ _ _ _ V g₂ g₃ A P₀ Q hQ basis β₁ base mark proj hell φ₁ orig pv T _ pr κ sec hsec lift d₀ idx roots vec tor root c₀ raw Y collapseIndex ok row col
  obtain ⟨exc,r,extra,total,matrix,valid⟩ :=
    rows k hk V g₂ g₃ P₀ Q hQ basis β₁ base mark proj φ₁ orig pv pr κ sec hsec lift idx roots
  refine ⟨exc,r,extra,total,matrix,?_⟩
  intro left right move
  have same (t : Y) : right (move t) = left t := right.apply_symm_apply (left t)
  refine ⟨same,fun t => by rw [same t],?_⟩
  intro t ht perm₀ u hu β' ρ z w w'
  have good : perm₀ u ∉ exc := by rw [hu]; exact ht
  obtain ⟨phase,coeff⟩ := valid perm₀ u good β' ρ
  refine ⟨phase,?_⟩
  intro L₀ _ axis n₀ tfield poly a row₁ col₁ W pt jet
  have h := coeff axis n₀ tfield poly a
  exact Eq.trans h (congrArg (fun y : Y => jet (raw (y.toAdd ∘ collapseIndex))) hu)
#print axioms n7SingleJointGood
/-- Fix both matrices and the column before summation. No rowwise choice of column. -/
theorem n7SingleFixedColumn {Y J C F : Type} [Fintype J] [Field F]
    (left right : Equiv.Perm Y) (exc : Finset Y)
    (coeff : Y → J → F) (a b : Y → J → F)
    (ha : ∀ t, left t ∉ exc → ∀ j, a t j = coeff (left t) j)
    (hb : ∀ t, right t ∉ exc → ∀ j, b t j = coeff (right t) j)
    (U : Matrix J C F) (c : C) (t : Y) (ht : left t ∉ exc) :
    (∑ j, a t j * U j c) = ∑ j, b (right.symm (left t)) j * U j c := by
  have h : right (right.symm (left t)) ∉ exc := by simpa only [Equiv.apply_symm_apply] using ht
  apply Finset.sum_congr rfl
  intro j _
  rw [ha t ht j, hb _ h j, Equiv.apply_symm_apply]
#print axioms n7SingleFixedColumn
end Q484.HeightFull

