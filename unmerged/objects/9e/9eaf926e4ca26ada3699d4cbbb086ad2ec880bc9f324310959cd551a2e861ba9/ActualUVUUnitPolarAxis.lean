import Q484.HeightFull.ActualUVUUnitSharedAxis
import Q484.HeightFull.ActualUUUPolarTests
import Q484.HeightFull.ActualUVUUnitShared
open Q484.Curve WeierstrassCurve.Projective Q484.Height Q484.Height.MarkedProjection
open CategoryTheory.Limits Q484.AddGraph Q484.Main
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

local notation "σ" => A.variety.hom

variable {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "P₀" => (pairBase π σ)
theorem unitVUUPolarAxis {L : (pullback σ σ).Opens} [LocallyOfFiniteType (X₀).hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (delta : Γ(((f ⁻¹ᵁ U K 2) ⊓ actionPolarOpen f d : A.variety.left.Opens).toScheme,⊤))
    (hd : delta * (A.variety.left.homOfLE (show ((f ⁻¹ᵁ U K 2) ⊓ actionPolarOpen f d : A.variety.left.Opens) ≤ actionPolarOpen f d from inf_le_right)).appTop (actionPolarParam f d) = 1)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (uniform : A.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = uniform y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ f) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ f) i hi j)
    [IrreducibleSpace A.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ d)
    (i : 𝔸(Unit; (f ⁻¹ᵁ U K 2).toScheme) ⟶ E)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ E)
    (hi : IsPullback (𝔸(Unit; (f ⁻¹ᵁ U K 2).toScheme) ↘ (f ⁻¹ᵁ U K 2).toScheme) i (f ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (k : K) (he : f ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range f = ↑(vectorCubicSet k d))
    (v : L.toScheme ⟶ (actionPolarOpen f d).toScheme) (u : L.toScheme ⟶ (f ⁻¹ᵁ U K 2).toScheme)
    (hv : v ≫ (actionPolarOpen f d).ι = L.ι ≫ pullback.fst σ σ)
    (hu : u ≫ (f ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.snd σ σ)
    (outL : L.toScheme ⟶ (f ⁻¹ᵁ U K 2).toScheme)
    (houtL : outL ≫ (f ⁻¹ᵁ U K 2).ι = L.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left) :
    let O := ((f ⁻¹ᵁ U K 2) ⊓ actionPolarOpen f d : A.variety.left.Opens)
    let pr : X₀ ⟶ A.variety := Over.homMk π rfl
    let e := actualBostKernelPoint pr (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    let F := (lift (toUnit X₀ ≫ e) (𝟙 X₀)).left ≫ P₀
    Dense ((F ⁻¹ᵁ L : E.Opens) : Set E) →
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection (f ⁻¹ᵁ U K 2) (actionPolarOpen f d) σ B),
      p ≫ L.ι = B.ι ∧ (∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop (v.appTop (actionPolarParam f d)) = 0 → ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι) ∧ Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) ∧
      (p ≫ outL) ≫ (f ⁻¹ᵁ U K 2).ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left ∧
      OnPatch (actionPolarParam f d) (fst A.variety A.variety * snd A.variety A.variety).left
        (actualUUUTest (A:=A) O (pullback.fst σ σ) (pullback.snd σ σ))
        (actualUUUSlope (A:=A) O (pullback.fst σ σ) (pullback.snd σ σ) uniform) c (.inl (p ≫ outL)) ∧
      ∀ {J H : Type} (F : J → (pullback σ σ).Opens) (G : H → (pullback σ σ).Opens)
        (a : ∀ k, (F k).toScheme ⟶ ((f ⁻¹ᵁ U K 2)).toScheme) (q : ∀ k, (G k).toScheme ⟶ ((actionPolarOpen f d)).toScheme)
        (t : ∀ k, BaseCorrection (f ⁻¹ᵁ U K 2) (actionPolarOpen f d) σ (F k)) (e : ∀ k, BaseCorrection (f ⁻¹ᵁ U K 2) (actionPolarOpen f d) σ (G k))
        (k : J),
        (⟨F k,a k,t k⟩ : uuuPatch (curve:=A) (f ⁻¹ᵁ U K 2) (actionPolarOpen f d)) = ⟨B,p ≫ outL,c⟩ →
        PolarUnit f d uniform rep π he delta hd i j F G a q t e o := by
  intro O pr e F dense
  obtain ⟨B,p,c,hp,axisMem,hdense,hout,onPatch,unitLaw⟩ :=
    unitVUUSharedAxis π f d h pivot uniform rep hb i j hi hj o ho k he image v u hv hu outL houtL dense
  refine ⟨B,p,c,hp,axisMem,hdense,hout,onPatch,?_⟩
  intro J H F' G a q t e' l same
  let Y₀ := Over.mk (π ≫ σ)
  let law := fun (m : Y₀ ⊗ Y₀ ⟶ Y₀) (z : uuuPatch (curve:=A) (f ⁻¹ᵁ U K 2) (actionPolarOpen f d)) =>
    ∃ v, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ z.1) z.2.2
        (IsOpenImmersion.lift z.1.ι (((pairBase π σ) ⁻¹ᵁ z.1).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) v ∧
        ((pairBase π σ) ⁻¹ᵁ z.1).ι ≫ m.left =
          homOfVector ((IsOpenImmersion.lift z.1.ι (((pairBase π σ) ⁻¹ᵁ z.1).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ z.2.1)
          (fun _ : Unit => v) ≫ i
  intro proj unit inv m data
  have calcPatch : law m ⟨F' l,a l,t l⟩ := data.2.2.2.2.2.1 l
  rw [same] at calcPatch
  exact unitLaw proj unit m data.1 data.2.1 data.2.2.2.1 calcPatch

#print axioms unitVUUPolarAxis
end
end Q484.HeightFull.ActualVectorAtlas

