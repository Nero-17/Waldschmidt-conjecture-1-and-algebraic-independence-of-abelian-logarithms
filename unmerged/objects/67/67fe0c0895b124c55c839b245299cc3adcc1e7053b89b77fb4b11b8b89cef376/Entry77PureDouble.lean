import Q484.SingleCrystal.ChainDoubleAssemble
import Q484.SingleCrystal.ChainVectorEquivariant
namespace Q484.Katz
open Q484.JointCrystal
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
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem entry77PureDouble [IsEmpty I] (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve W₀ W₁ i) F)
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (h₀ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₀ F (φ₀ (β₀.symm (v.1,v.2)).val) =
      (data (.inr (false,j))).u (Λ (.inr (false,j)) v / N))
    (h₁ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inr (true,j))).u (Λ (.inr (true,j)) v / N))
    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (he₀ : ∀ (g : F ≃ₐ[K] F) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, (data i).u x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i ((data i).u x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,quasi i v) = 0)
    (axis₀ : ∀ j (x : killedBy N A₀), x.val ≠ 0 →
      N • (sectionV (.inr (false,j)) (complexPointEmbedding W₀ F (φ₀ x.val)) +
        inc (.inr (false,j)) (algebraMap F ℂ (M₀.value (M₀.pure β₀ x.val)))) = 0)
    (axis₁ : ∀ j (x : killedBy N A₁), x.val ≠ 0 →
      N • (sectionV (.inr (true,j)) (complexPointEmbedding W₁ F (φ₁ x.val)) +
        inc (.inr (true,j)) (algebraMap F ℂ (M₁.value (M₁.pure β x.val)))) = 0)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F) :
    ChainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω 0 0 charts periods imag g₂ Y
      W₀ W₁ (fun _ _ => 0) 0 φ₀ φ₁ (vector M₀ M₁ β₀ β (0 : E →+ (I → M₁.E.ambientPoints F)))
      tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  have hzero : (0 : I → Fin 2 → ℂ) = twistLiftColumns (0 : I → ℂ) 0 := Subsingleton.elim _ _
  rw [hzero]
  haveI : ∀ i, IsEmpty (Lab i) := by
    rintro (i | i)
    · exact isEmptyElim i
    · exact inferInstanceAs (IsEmpty Empty)
  refine chainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω 0 0 0 Λ quasi blocks W₀ W₁
    0 (fun _ i => isEmptyElim i) φ₀ φ₁ charts periods data imag g₂ Y hi hg
    (fun _ j => isEmptyElim j) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    h₀ h₁ 0 (vector M₀ M₁ β₀ β (0 : E →+ (I → M₁.E.ambientPoints F))) tor inj₀ inj
    (fun i => isEmptyElim i) (fun _ j => isEmptyElim j) (fun _ _ i => isEmptyElim i)
    (fun _ i => isEmptyElim i) he₀ he₁ ?_ expV sectionV inc vertical chart period
    (fun i => isEmptyElim i) 0 (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) 0
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i) ?_
  · exact ⟨fun g r z a b _ => vector_equivariant M₀ M₁ β₀ β
      (0 : E →+ (I → M₁.E.ambientPoints F)) (fun _ _ i => isEmptyElim i) g r z a b,
      fun _ _ _ _ _ _ _ j => isEmptyElim j⟩
  · intro x y r z a b keep
    refine ⟨?_,fun i => isEmptyElim i⟩
    rintro (i | ⟨_ | _,j⟩)
    · exact isEmptyElim i
    · rw [gridPeriodCount,zero_smul]
      exact axis₀ j (y.2.1 j) (keep.2.1 j)
    · rw [gridPeriodCount,zero_smul]
      exact axis₁ j (y.2.2 j) (keep.2.2 j)
#print axioms entry77PureDouble
end
end Q484.Katz
