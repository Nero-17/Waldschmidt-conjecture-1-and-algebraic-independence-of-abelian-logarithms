import Q484.HeightFull.N7OriginModelActual
import Q484.HeightFull.ActualPolarJinInputN7
import Q484.HeightFull.N7LocalOriginGenerator
import Q484.HeightFull.ActualOriginCoordinateSupply
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve Q484.Main Q484.Local
open Q484.Rank Q484.AddSection ActualVectorAtlas
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety
open MvPolynomial
theorem n7OriginFullGenerator {F : Type} [Field F] [Algebra L₀ F]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e)
      (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin) (i : jin.X ≅ A.variety)
    (hi : i.hom.left ≫ e = jin.i)
    (law : ActionArchLaw g₂ g₃ jin)
    (chart :
      letI := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding.toAlgebra
      let P := (p₀).left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
      let Q := (p₀).left ⁻¹ᵁ (actionPolarOpen e (markedShort g₂ g₃).a₆)
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      let B := Γ((bostBaseOpen X₀ Q).left,⊤)
      let C := Γ(W.left,⊤)
      ∃ (s w h : F) (a₄ a₆ : L₀) (j : Γ(W.left,⊤) →+* F),
        h = 1 - algebraMap L₀ F a₄ * s * w - algebraMap L₀ F a₆ * w^2 ∧
        w*h = s^3 ∧ h ≠ 0 ∧ s ≠ 0 ∧ Function.Injective j ∧
        (∀ c, j (σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) = algebraMap L₀ F c) ∧
        (∀ f : MvPolynomial (Fin 2) L₀, ∃ v, j (a.left.appTop v) = aeval ![s/w,w⁻¹] f) ∧
        (∀ z, z ∈ Algebra.adjoin L₀ ({s,w,h⁻¹} : Set F) ↔ ∃ f, j (b.left.appTop f) = z) ∧
        ∃ (_ : Algebra B C) (u : B), IsLocalization.Away u C ∧
          (∀ f, algebraMap B C f = b.left.appTop f) ∧ j (b.left.appTop u) = s) :
    N7AtlasLocalInput A := by
  let σ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  letI := σ.toAlgebra
  letI : IsMonHom i.inv := (n7OriginModelActual (A:=A) g₂ g₃ e he image org jin ho i hi).1
  obtain ⟨_,ell,u,rep⟩ :=
    actualPolarJinInputN7 (A:=A) g₂ g₃ e he image jin i hi law σ
  letI := ell
  obtain ⟨hv,cover,_,_,_⟩ := actualOriginCoordinateSupply (A:=A) e
    (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ he image u rep
  exact n7LocalOriginGenerator (A:=A) (F:=F) (e ⁻¹ᵁ U K 2)
    (actionPolarOpen e (markedShort g₂ g₃).a₆) cover (hyperplane_affine e 2) hv chart

#print axioms n7OriginFullGenerator
end Q484.HeightFull


