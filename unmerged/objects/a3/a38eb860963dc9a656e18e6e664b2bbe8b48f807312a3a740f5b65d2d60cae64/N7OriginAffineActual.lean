import Q484.HeightFull.N7OriginModelActual
import Q484.HeightFull.ActualPolarJinInputN7
import Q484.HeightFull.N7LocalAffineBoundary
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
theorem n7OriginAffineActual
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
    (span :
      letI := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding.toAlgebra
      let P := (p₀).left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
      let Q := (p₀).left ⁻¹ᵁ (actionPolarOpen e (markedShort g₂ g₃).a₆)
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      ∃ z : Γ(W.left,⊤), ∀ q : Γ(W.left,⊤), ∃ c : L₀, ∃ h k,
        a.left.appTop h - b.left.appTop k =
          q - z * σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) :
    N7AtlasLocalInput A := by
  let σ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  letI := σ.toAlgebra
  letI : IsMonHom i.inv := (n7OriginModelActual (A:=A) g₂ g₃ e he image org jin ho i hi).1
  obtain ⟨_,ell,u,rep⟩ :=
    actualPolarJinInputN7 (A:=A) g₂ g₃ e he image jin i hi law σ
  letI := ell
  obtain ⟨hv,cover,_,_,_⟩ := actualOriginCoordinateSupply (A:=A) e
    (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ he image u rep
  exact n7LocalAffineBoundary (A:=A) (e ⁻¹ᵁ U K 2)
    (actionPolarOpen e (markedShort g₂ g₃).a₆) cover (hyperplane_affine e 2) hv span

#print axioms n7OriginAffineActual
end Q484.HeightFull

