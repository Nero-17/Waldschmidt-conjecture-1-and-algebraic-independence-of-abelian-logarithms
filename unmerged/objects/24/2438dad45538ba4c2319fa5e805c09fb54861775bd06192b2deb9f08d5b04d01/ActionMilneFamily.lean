import Q484.HeightFull.ActionMilneMark
import Q484.HeightFull.ActionMilneRigid
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local Q484.Projection.ProjectiveChart
open Q484.AddGraph Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {C : AbelianVariety K}
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

open CategoryTheory.Limits Q484.Height.IntegralTorus
set_option maxHeartbeats 3000000
theorem actionMilneFamily {I : Type} {J : I → Type} (e : C.variety.left ⟶ space (Fin 3) K) (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φK : BK →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (projC : ℂ →+ C.pointsOver ℂ) (log : (markedShort g₂ g₃).Point → ℂ)
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)

    (P : ∀ i, J i → BK)
    (T : ∀ i, J i → Over (Spec (.of K))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (π : ∀ i j, T i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (law : Q484.JointCrystal.CurveFieldTorusLaw K)
    (m : ∀ i j, ActionMilneModel (π i j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j))) :
    ∃ rigid : ∀ i j, schemeTorus K Unit ≅ pullback (π i j) (1 : Over.mk (𝟙 _) ⟶ C.variety),
      (∀ i j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T i j from actionKernelIncl (π i j) (rigid i j))) ∧
      actionKernelComult K ∧
      (∀ i j, ActionCartierCharts (π i j) (actionKernelIncl (π i j) (rigid i j)) e
        (projC (log (φK (P i j))))) ∧
      ∀ i j, actionKernelIncl (π i j) (rigid i j) = (m i j).inc := by
  have lines := fun i j => actionMilneRigid (π i j) law e _ (m i j)
  choose rigid heq hmon geom using lines
  refine ⟨rigid,hmon,actionMilneComult K law,?_,heq⟩
  obtain ⟨_,baseK⟩ := markedSelfArchBase e g₂ g₃ u rep φK inj compat
  let f := u.trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃))
  intro i j
  have hmark : projC (log (φK (P i j))) = restrictPoints C.variety (fieldPointArrow K ℂ) (P i j) :=
    (f.eq_symm_apply.mpr (lift _)).trans (baseK _)
  rw [hmark]
  exact geom i j
#print axioms actionMilneFamily
end Q484.HeightFull
