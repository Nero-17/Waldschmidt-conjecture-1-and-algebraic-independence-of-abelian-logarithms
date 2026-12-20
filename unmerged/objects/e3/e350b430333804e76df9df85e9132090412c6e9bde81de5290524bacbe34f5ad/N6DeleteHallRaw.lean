import Q484.HeightFull.N6DeleteHallLetter
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype

open Q484.HeightGrid Q484.Smooth
open Q484.Signed.Direct Q484.Mixed Q484.Readout Q484.CrystalFull Q484.Scales Filter
open AlgebraicGeometry Q484.Height.SigmaPeriods Q484.Geometry Q484.PositiveSection Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option synthInstance.maxSize 8192

theorem n6DeleteHallRaw (e : Fin d ≃ SingleCol I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {K F Z : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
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
    let collapseIndex := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (manyNodeDoubleGood (fun z i => base i z) mark)
    ∃ exc : Finset Y, let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ collapseIndex))

    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ (perm₀ : Equiv.Perm Y) (t : Y), perm₀ t ∉ exc →
        ∀ (β' : killedBy N A ≃+ ZMod N × ZMod N) (r : ZMod N ≃+ ZMod N),
        let z := (perm₀ t).toAdd
        let w := (z ∘ e.symm) ∘ collapseCol
        let w' := chosenBasisChange β₁ β' r w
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
            (if ok (z ∘ collapseIndex) then jet (pt z) else 0) else 0) = jet (raw (z ∘ collapseIndex)) := by
  filter_upwards [n6DeleteHallLetter (K:=WindowLabels) e] with m rows
  intro k hk nz N K F Z _ _ _ _ _ _ V g₂ g₃ A P₀ Q hQ basis β₁ base mark proj hell φ₁ orig pv T _ pr κ sec hsec lift d₀ idx roots vec tor root c₀ raw Y collapseIndex ok
  obtain ⟨exc,extra,total,valid⟩ := rows k hk P₀ Q hQ basis β₁ base mark proj idx
  refine ⟨exc,extra,total,?_⟩
  intro perm₀ t ht β' r z w w' L₀ _ axis n₀ tfield poly a
  exact valid perm₀ t ht β' r axis raw n₀ (algebraMap K F g₂) (algebraMap K F ∘ tfield) poly a
#print axioms n6DeleteHallRaw
end Q484.JointCrystal


