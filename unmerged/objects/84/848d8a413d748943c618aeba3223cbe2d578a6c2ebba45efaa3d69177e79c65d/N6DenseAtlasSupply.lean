import Q484.HeightFull.ActualBostCubicDenseSupply
import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualBostPicBridge
import Q484.HeightFull.N6OriginRepresentative
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (W : WeierstrassCurve.Affine K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e W.a₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.Obj
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection
def N6DenseAtlasLaw : Prop :=
  ∀ (X : Over (Spec (.of K))) (π : X ⟶ A.variety)
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e W.a₆) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ X.left) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X.left)
    (hi₀ : IsPullback p₁ i (O₀).ι π.left)
    (hj : IsPullback p₂ j (V₀).ι π.left)
    (glue : picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j)

  (o : Spec (.of K) ⟶ (V₀).toScheme)
  (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    , ∃ (unitMap : 𝟙_ (Over (Spec (.of K))) ⟶ X) (m : X ⊗ X ⟶ X) (n : X ⟶ X),
    m ≫ π = (CartesianMonoidalCategory.fst X X ≫ π) * (CartesianMonoidalCategory.snd X X ≫ π) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X ⊗ X =>
      plus m (p ≫ CartesianMonoidalCategory.fst X X) (p ≫ CartesianMonoidalCategory.snd X X) = plus m (p ≫ CartesianMonoidalCategory.snd X X) (p ≫ CartesianMonoidalCategory.fst X X)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X ⊗ X) ⊗ X =>
      let x := p ≫ CartesianMonoidalCategory.fst (X ⊗ X) X ≫ CartesianMonoidalCategory.fst X X
      let y := p ≫ CartesianMonoidalCategory.fst (X ⊗ X) X ≫ CartesianMonoidalCategory.snd X X
      let z := p ≫ CartesianMonoidalCategory.snd (X ⊗ X) X
      plus m (plus m x y) z = plus m x (plus m y z)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X => plus m (toUnit (Over.mk (fieldSpecMap K ℂ)) ≫ unitMap) p = p) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X => plus m p (p ≫ n) = toUnit (Over.mk (fieldSpecMap K ℂ)) ≫ unitMap) ∧
    ∀ (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)),
    actualBostKernelPoint π V₀ j hj o ho T (z+w) =
      plus m (actualBostKernelPoint π V₀ j hj o ho T z) (actualBostKernelPoint π V₀ j hj o ho T w)

end
section
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection Q484.Main Q484.Curve
open scoped CategoryTheory.Obj Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

def N6DenseAtlasSource : Prop :=
  ∀ [GrpObj ShortX] [IsCommMonObj ShortX] [Smooth (ShortX).hom] [GeometricallyConnected (ShortX).hom],
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
    letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) →
    N6OriginRepresentative (A:=A) e ∧
    N6DenseAtlasLaw (A:=A) e (markedShort g₂ g₃) ∧
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E (AlgebraicClosure K)

theorem n6DenseAtlasSupply (source : N6DenseAtlasSource g₂ g₃) :
    ActualBostOriginAtlas g₂ g₃ := by
  unfold ActualBostOriginAtlas
  intro grp comm sm conn A e org
  letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
  obtain ⟨⟨C,ell,u,rep⟩,law,compare⟩ := @source grp comm sm conn org
  let W := markedShort g₂ g₃
  obtain ⟨ha,cover,o,ho,d,X,π,i,j,hd,hi,hj,glue⟩ :=
    actualOriginCoordinateSupply (A:=A) e W.a₄ W.a₆
      (vectorCubicClosed _ _).2.1 (vectorCubicClosed _ _).2.2.1 u rep
  let Y := Over.mk (π ≫ A.variety.hom)
  let f : Y ⟶ A.variety := Over.homMk π rfl
  let O := e ⁻¹ᵁ U K 2
  let V := actionPolarOpen e W.a₆
  let l := (vectorOpenLE A (inf_le_left (a := O) (b := V))).left
  let r := (vectorOpenLE A (inf_le_right (a := O) (b := V))).left
  have hl := A.variety.left.homOfLE_ι (inf_le_left (a := O) (b := V))
  have hr := A.variety.left.homOfLE_ι (inf_le_right (a := O) (b := V))
  obtain ⟨one,m,n,base,hc,hassoc,hu,hn,add⟩ :=
    law Y f d l r hl hr hd i j hi hj glue o ho
  exact actualBostCubicDenseSupply (A:=A) e W ha Y f one m n base hc hassoc hu hn
    cover (AlgebraicClosure K) d l r hl hr hd i j hi hj glue o ho add compare

#print axioms n6DenseAtlasSupply
end
end Q484.HeightFull



