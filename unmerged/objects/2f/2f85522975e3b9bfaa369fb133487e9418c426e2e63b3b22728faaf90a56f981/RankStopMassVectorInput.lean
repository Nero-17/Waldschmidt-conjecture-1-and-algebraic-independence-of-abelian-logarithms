import Q484.SingleCrystal.ChainRootSigmaInput
import Q484.SingleCrystal.ChainVectorRead
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    (P₀ Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem rankStopMassVectorInput [Fintype I] (hQ : N • Q = P₀)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (π : I → E →+ A₁) (p : E →+ (I → M₁.E.ambientPoints F))
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    (mark : ∀ i : I, upperMarks i → A₁)
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (read : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → F → T i)
    (target : ∀ i, T i)
    (hm : ∀ i (y : M₁.E.ambientPoints F) (m : ℕ), M₁.E.project _ y ≠ 0 →
      N • y = m • p P₀ i →
      N • read (.inl i) (complexPointEmbedding W₁ F (φ₁ (M₁.E.project _ y))) (M₁.value y) =
        m • target (.inl i))
    (ha : ∀ i (y : killedBy N A₀), y.val ≠ 0 →
      N • read (.inr (false,i)) (complexPointEmbedding W₀ F (φ₀ y.val)) (M₀.value (M₀.pure β₀ y.val)) = 0)
    (hb : ∀ i (y : killedBy N A₁), y.val ≠ 0 →
      N • read (.inr (true,i)) (complexPointEmbedding W₁ F (φ₁ y.val)) (M₁.value (M₁.pure β y.val)) = 0) :
    let base := fun a i => π i a
    let vec := vector M₀ M₁ β₀ β p
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleGood («A₀»:=M₀.A.pointsOver F) (N:=N) base mark)
    ∀ key : G,
      let y := curveModelDecode N P₀ Q hQ basis β₀ β (key ∘ idx.symm)
      let r := key (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      keep key → ∀ i, N • read i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
        (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) (vec r z a b i) = gridPeriodCount I r.val i • target i := by
  intro base vec keep key y r z a b hk i
  change manyNodeDoubleGood («A₀»:=M₀.A.pointsOver F) (N:=N) base mark r z a b at hk
  rcases i with i | ⟨b',i⟩
  · change N • read (.inl i) (complexPointEmbedding W₁ F (φ₁ (π i z))) (M₁.value (p z i)) = r.val • target (.inl i)
    rw [πeq]
    apply hm
    · rw [← πeq]
      exact (hk.1 i).1
    · have hz : N • z = r.val • P₀ := by
        let s := (columnSplit I N (key ∘ idx.symm)).1
        change N • curveModelMarked N P₀ ((markedCoordinates N P₀ Q hQ).symm (s.1,basis.symm s.2)) =
          s.1.val • P₀
        rw [curveModelMarked_coordinates,smul_add,show N • (basis.symm s.2).val = 0 from
          (basis.symm s.2).property,add_zero,smul_comm,hQ]
      change (N • p z) i = (r.val • p P₀) i
      rw [← map_nsmul,hz,map_nsmul]
  · cases b'
    · rw [gridPeriodCount,zero_smul]
      exact ha i (y.2.1 i) (hk.2.1 i)
    · rw [gridPeriodCount,zero_smul]
      exact hb i (y.2.2 i) (hk.2.2 i)
#print axioms rankStopMassVectorInput
end
end Q484.JointCrystal


