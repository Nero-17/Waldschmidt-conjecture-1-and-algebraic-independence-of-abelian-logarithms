import Q484.HeightComplex.RankArchJointVector
import Q484.HeightComplex.RankArchJointBase
import Q484.HeightComplex.RankArchJointTor
import Q484.HeightComplex.RankArchOrigin
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option quotPrecheck false
variable {L I : Type} [Field L] [LinearOrder I] [Fintype I]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    {torus : PairIndex I → Over (Spec (.of L))} [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    {G₀ : Over (Spec (.of L))} [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
local instance jointStarProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive


open Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
include sq joint in
theorem rankArchJointStar
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {g₂ g₃ : L} (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    (cover : ∀ (i : I) (j : upperMarks i), Function.Surjective
      (markedGroundMap (torBase (labelPair i j)))) :
    let liftV := fun i => vE ≫ Pi.π (fun _ : I => E.total) i
    ∃ (a : I → A.points) (R : I → E.points) (Rstar : schemePoints G (fieldSource L)),
    let P := fun (i : I) (j : upperMarks i) => a j.val
    (∀ i, φ₀ (a i) = points i) ∧
    (∀ i j, φ₀ (P i j) = points j.val) ∧
    (∀ i, markedGroundMap (liftV i) Rstar = R i) ∧
    (∀ i, φ₀ (markedGroundMap (liftV i ≫ E.projection) Rstar) = points i) ∧
    (∀ i, E.project _ (R i) = a i) ∧
    ∀ i, ∃ hy : (markedSelfEquiv A.variety (a i)).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        markedSelfEquiv E.total (R i) = sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) hy ∧
        vectorAt E (markedSelfEquiv E.total (R i))
          (sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) hy) = 0 := by
  intro liftV
  obtain ⟨a,R,ha,hproj,hval⟩ := rankArchJointVector E e s hs φ₀ sur points ind compat₀
  choose b hb using fun i j => cover i j (a i)
  obtain ⟨Rstar,hR,_⟩ := rankArchJointBase E torBase u₀ v₀ sq r₀ vE joint a R b hproj hb
  refine ⟨a,R,Rstar,ha,fun _ j => ha j.val,hR,?_,hproj,hval⟩
  intro i
  have he : markedGroundMap (liftV i ≫ E.projection) Rstar =
      E.project _ (markedGroundMap (liftV i) Rstar) := by
    apply Additive.toMul.injective
    exact (Category.assoc Rstar.toMul (liftV i) E.projection).symm
  rw [he,show markedGroundMap (liftV i) Rstar = R i from hR i,hproj,ha]
#print axioms rankArchJointStar
end Q484.Height
