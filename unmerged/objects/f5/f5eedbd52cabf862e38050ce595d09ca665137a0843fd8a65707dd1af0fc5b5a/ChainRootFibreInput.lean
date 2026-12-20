import Q484.SingleCrystal.ChainRootInput
import Q484.SingleCrystal.ChainRootFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I F K : Type} [LinearOrder I] [Fintype I]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable {Ext : Over (Spec (.of K))} [GrpObj Ext] [IsCommMonObj Ext]
    {Z : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (Z j)] [∀ j, IsCommMonObj (Z j)]
local notation "E" => (schemePoints Ext (Over.mk (fieldSpecMap K F)))
local notation "pair(" i "," j ")" => (Subtype.mk (i,Subtype.val j) (Subtype.property j) : PairIndex I)
variable
    (P₀ Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
private lemma fibreSub {H T : Type} [AddCommGroup H] [AddCommGroup T] (p : T →+ H) (s : H → T) (hs : ∀ a, p (s a) = a) (a b : H) :
    s a + s b - s (a+b) ∈ p.ker := by
  change p _ = 0
  rw [map_sub,map_add,hs,hs,hs,sub_self]

theorem chainRootFibreInput
    (f : ∀ j, Z j ⟶ M₁.A.variety)
    (a₀ : Ext ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (a₁ : Ext ⟶ (∏ᶜ Z))
    (sq : IsPullback a₀ a₁ (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, IsMonHom (f j)] [∀ i, IsMonHom (a₀ ≫ Pi.π (fun _ : I => M₁.A.variety) i)]
    [∀ j, IsMonHom (a₁ ≫ Pi.π Z j)] :
    let π := fun i => mapFieldPoints (L:=F) (a₀ ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f (pair(i,j)))
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (a₁ ≫ Pi.π Z (pair(i,j)))
    (∀ i j (x : E), πT i j (liftT i j x) = π i x) ∧
    (∀ (g : F ≃ₐ[K] F) i j (x : E), liftT i j (g • x) = g • liftT i j x) ∧
    (∀ x : E, (∀ i, π i x = 0) → (∀ i j, liftT i j x = 0) → x = 0) ∧
    (∀ (a : I → A₁) (b : ∀ (i : I) (j : upperMarks i), schemePoints (Z (pair(i,j))) (Over.mk (fieldSpecMap K F))),
      (∀ i j, πT i j (b i j) = a i) → ∃ x : E, (∀ i, π i x = a i) ∧ ∀ i j, liftT i j x = b i j) := by
  intro π πT liftT
  let e := schemeFibreEquiv (L:=F) f a₀ a₁ sq
  refine ⟨fun i j x => (e x).property (pair(i,j)), fun g i j x => mapFieldPoints_smul _ g x,?_,?_⟩
  · intro x hx hy
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    refine Prod.ext (funext hx) ?_
    funext k
    rcases k with ⟨⟨i,l⟩,hil⟩
    exact hy i ⟨l,hil⟩
  · intro a b hb
    let y : fibreGroup (fun j => mapFieldPoints (L:=F) (f j)) :=
      ⟨(a,fun k => b k.val.1 ⟨k.val.2,k.property⟩), fun k => hb k.val.1 ⟨k.val.2,k.property⟩⟩
    refine ⟨e.symm y,fun i => ?_,fun i j => ?_⟩
    · exact congrArg (fun x => x.val.1 i) (e.apply_symm_apply y)
    · exact congrArg (fun x => x.val.2 (pair(i,j))) (e.apply_symm_apply y)
#print axioms chainRootFibreInput
end
end Q484.JointCrystal
