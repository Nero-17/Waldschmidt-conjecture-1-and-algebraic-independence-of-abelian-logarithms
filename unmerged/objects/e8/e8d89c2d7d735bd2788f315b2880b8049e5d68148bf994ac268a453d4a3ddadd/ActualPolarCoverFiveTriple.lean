import Q484.HeightFull.ActualPolarCoverFiveJoin
import Q484.HeightFull.ActualUUVAll
import Q484.HeightFull.ActualUUUPairCover
import Q484.HeightFull.ActualPolarLawNeighborhood
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical CategoryTheory.Obj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option quotPrecheck false
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory ActualVectorAtlas
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom
local notation "F₀" => (fst A.variety A.variety).left
local notation "G₀" => (snd A.variety A.variety).left
local notation "M₀" => (fst A.variety A.variety * snd A.variety A.variety).left
local notation "Z₀" => Spec (.of ℂ)
local notation "O₀" => (0 : A.pointsOver ℂ).toMul.left

theorem polarPairTriple {L : (pullback σ σ).Opens} {R S T : A.variety.left.Opens}
    (hl : (F₀ ⁻¹ᵁ R) ⊓ (G₀ ⁻¹ᵁ S) ⊓ (M₀ ⁻¹ᵁ T) ≤ L)
    (P Q : A.pointsOver ℂ)
    (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ R)
    (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ S)
    (hs : (P+Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ T) :
    polarPairIn (A := A) L P Q := by
  apply polarPairInOfMem
  apply hl
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (lift P.toMul Q.toMul ≫ fst _ _).left (⊥ : PrimeSpectrum ℂ) ∈ R
    rwa [lift_fst]
  · change (lift P.toMul Q.toMul ≫ snd _ _).left (⊥ : PrimeSpectrum ℂ) ∈ S
    rwa [lift_snd]
  · change (lift P.toMul Q.toMul ≫ (fst _ _ * snd _ _)).left (⊥ : PrimeSpectrum ℂ) ∈ T
    rw [MonObj.comp_mul,lift_fst,lift_snd]
    exact hs

theorem polarPairAxisOrigin {L D : (pullback σ σ).Opens} {V : A.variety.left.Opens}
    (o : Z₀ ⟶ V.toScheme) (ho : o ≫ V.ι = O₀)
    (s : Γ(V.toScheme,⊤)) (hs : o.appTop s = 0)
    (v : L.toScheme ⟶ V.toScheme)
    (axis : ∀ z : Z₀ ⟶ L.toScheme, z.appTop (v.appTop s) = 0 →
       ∃ t : Z₀ ⟶ D.toScheme, t ≫ D.ι = z ≫ L.ι)
    {P Q : A.pointsOver ℂ} (hw : polarPairIn (A := A) L P Q)
    (hv : ∀ w : Z₀ ⟶ L.toScheme, w ≫ L.ι = (lift P.toMul Q.toMul).left →
      w ≫ v ≫ V.ι = O₀) :
    polarPairIn (A := A) D P Q := by
  obtain ⟨w,hw⟩ := hw
  have e : w ≫ v = o := (cancel_mono V.ι).mp (by rw [Category.assoc,hv w hw,ho])
  apply polarPairInOfAxis (v.appTop s) w hw _ axis
  change (w ≫ v).appTop s = 0
  rwa [e]

#print axioms polarPairTriple
#print axioms polarPairAxisOrigin
end Q484.HeightFull
