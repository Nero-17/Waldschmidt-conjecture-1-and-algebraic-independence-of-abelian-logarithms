import Q484.HeightFull.ActualBostCubicNonSplit
import Q484.HeightFull.ActionArchInput
import Q484.HeightFull.ActualBostTransfer
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.JointCrystal Q484.Curve Q484.Main Q484.Height Q484.HeightGrid Q484.Local
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b₆ : K)
    (L : Type) [Field L] [Algebra K L]
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e b₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

def ActualBostCubicAtlas : Prop :=
  IsAffineOpen V₀ ∧ ∃ (E : VectorExtension A)
    (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ E.total.left) (j : 𝔸(Unit; (V₀).toScheme) ⟶ E.total.left),
    actualBostLineComparison E L ∧
    d * (show (I₀).toScheme ⟶ (V₀).toScheme from (vectorOpenLE A (inf_le_right (a := O₀) (b := V₀))).left).appTop
      (actionPolarParam e b₆) = 1 ∧
    IsPullback p₁ i (O₀).ι E.projection.left ∧
    IsPullback p₂ j (V₀).ι E.projection.left ∧
    picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j

theorem actualBostCubicAnalytic [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (sigma : ActionArchSigma)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (atlas : ActualBostCubicAtlas (A:=A) e (markedShort g₂ g₃).a₆ L) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 := by

  haveI : (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective.IsElliptic := by
    constructor
    change IsUnit (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Δ
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W := markedShort g₂ g₃)).map
      (algebraMap K K)).map (algebraMap K ℂ)
  obtain ⟨ha,E,d,i,j,compare,hd,hi,hj,glue⟩ := atlas

  obtain ⟨⟨a,b,ind⟩,exp,_,kernel,aff⟩ := actionArchExp lattice uniform g₂ g₃
  obtain ⟨S,u,v,diff,one,norm,zeros,first,second,_⟩ := actionArchSigma sigma ⟨a,b,ind⟩
  let V := actionPolarOpen e (markedShort g₂ g₃).a₆
  let l := (vectorOpenLE A (inf_le_left (a := O₀) (b := V))).left
  let r := (vectorOpenLE A (inf_le_right (a := O₀) (b := V))).left
  refine ⟨E,actualBostCubicNonSplit (A:=A) (F:=K) e (markedShort g₂ g₃) image rfl rfl rfl
    he ha E L compare d l r ?_ ?_ hd i j hi hj glue exp a b u v ind diff one norm zeros
    first second kernel aff⟩
  · exact A.variety.left.homOfLE_ι (inf_le_left (a := O₀) (b := V))
  · exact A.variety.left.homOfLE_ι (inf_le_right (a := O₀) (b := V))

#print axioms actualBostCubicAnalytic
end Q484.HeightFull



