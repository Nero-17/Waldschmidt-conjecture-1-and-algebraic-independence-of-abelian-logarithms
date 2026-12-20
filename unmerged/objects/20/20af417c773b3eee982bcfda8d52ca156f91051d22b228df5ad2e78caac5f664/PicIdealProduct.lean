import Q484.HeightFull.PicIdealCube
import Q484.HeightFull.PicTotalProduct
import Q484.HeightFull.PicTotalActual
import Q484.HeightFull.PicGeoClosed
import Q484.HeightFull.PicGeoIdealCover
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open WeierstrassCurve.Projective
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

/-- Milne, Abelian varieties (1986), p.111, Corollary 6.5 applied to
the two projections and a constant. Every covering atlas and every
unit cocycle on its opens are allowed, independently of the generators. -/
def PicIdealMilne65 (A : AbelianVariety K) : Prop :=
  ∀ (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen A (i.V ⊓ j.V)).left, ⊤)ˣ),
    (∀ y : A.variety.left, ∃ i : PicGeoIdeal e b, y ∈ i.V) →
    (∀ i j k : PicGeoIdeal e b, PicGeoUnitTriple i.V j.V k.V (r i j) (r i k) (r j k)) →
    ∀ x : A.points, PicIdealCube65 x r

theorem picIdealProduct (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (x : C.points) (milne : PicIdealMilne65 C) :
    ∃ (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ),
      (∀ i j : PicGeoIdeal e b,
        (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
        (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * (r i j).val) ∧
      ∃ (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (closed : IsClosedImmersion zero)
        (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}),
        (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧ PicGeoRepresent e b x L zero vec ∧
        ∃ (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
          (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
            (inc i) i.W.ι L.hom),
          ∃ hz : ∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
            homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i,
          (∀ i j : PicGeoPair e b x, picGeoGlueSwap i.W j.W (picTotalRatio r i j) ≫
            picGeoGlueFirst j.W i.W ≫ inc j = picGeoGlueFirst i.W j.W ≫ inc i) ∧
          (∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
            (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) =
              picGeoPointCoord L a i.W ha (picGeoLocalPullback (H i)) (vec a g) *
                i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ∧
          ∃ sec : zero ≫ L.hom = 𝟙 C.variety.left, IsSeparated L.hom ∧ LocallyOfFiniteType L.hom ∧
          let U := fun i : PicGeoPair e b x => i.W
          let w := fun i j : PicGeoPair e b x => picTotalRatio r i j
          let G := picIdealTotal C L zero
          let π := picIdealProj C L zero
          ∃ k : ∀ {X : Scheme.{0}} (f g h : PicFrame (B := C.variety) U X), f.good g h → Γ(X, ⊤)ˣ,
    (∀ {X Y : Scheme.{0}} (u : Y ⟶ X) (f g h : PicFrame (B := C.variety) U X)
      (e : f.good g h), k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u e) =
        picGeoGlueUnit u (k f g h e)) ∧
    (∀ {X : Scheme.{0}} (f g h p q r : PicFrame (B := C.variety) U X)
      (e : f.good g h) (d : p.good q r) (a : f.base = p.base)
      (b : g.base = q.base) (c : h.base = r.base),
      k p q r d * picFrameDelta w f p a * picFrameDelta w g q b =
        picFrameDelta w h r c * k f g h e) ∧
    ∃ p : ∀ X : Over (Spec (.of K)), (X ⟶ G) → (X ⟶ G) → (X ⟶ G),
      (∀ {X Y : Over (Spec (.of K))} (u : Y ⟶ X) (x y : X ⟶ G),
        u ≫ p X x y = p Y (u ≫ x) (u ≫ y)) ∧
      (∀ X (x y : X ⟶ G), p X x y ≫ π = (x ≫ π) * (y ≫ π)) ∧
      (∀ X (x : X ⟶ G), Function.Bijective (p X x)) ∧
      ∀ X (x y : X ⟶ G), PicTriLocal
        (picFrameGraph (picTotalEquiv C L zero sec U inc H hz) k) x.left y.left (p X x y).left := by
  obtain ⟨r,hr,L,zero,closed,vec,hv,represent,inc,H,hz,glue,normal⟩ :=
    picTotalActual e a b he image origin regular u rep x
  have law (i j k : PicGeoIdeal e b) :
      PicGeoUnitTriple i.V j.V k.V (r i j) (r i k) (r j k) :=
    picTotalLiftLaw i.V j.V k.V _ _ _
      (picIdealFamilyTriple e b u rep regular r hr i j k)
  have cover := picGeoPairCover e a b he image origin regular x
  have props : zero ≫ L.hom = 𝟙 C.variety.left ∧ IsSeparated L.hom ∧
      LocallyOfFiniteType L.hom ∧ IsClosedImmersion zero := by
    apply picGeoClosed (L := L) (zero := zero)
    intro y
    obtain ⟨i,hi⟩ := cover y
    obtain ⟨R,hR,_⟩ := represent i.V i.Z i.s i.t i.f i.g i.hf i.hg i.hs i.ht i.W i.h i.k
    exact ⟨i.W,hi,_,_,R,hR⟩
  obtain ⟨sec,sep,fin,_⟩ := props
  have cube := milne e b r (picGeoIdealCover e a b he image origin regular) law x
  obtain ⟨k,knat,changeLaw⟩ := picIdealCubeK x r cube
  let U := fun i : PicGeoPair e b x => i.W
  let w := fun i j : PicGeoPair e b x => picTotalRatio r i j
  have shift : ∀ {X : Scheme.{0}} (f g h p q s : PicFrame (B := C.variety) U X)
      (e : f.good g h) (d : p.good q s) (a : f.base = p.base)
      (b : g.base = q.base) (c : h.base = s.base),
      k p q s d * picFrameDelta w f p a * picFrameDelta w g q b =
        picFrameDelta w h s c * k f g h e := by
    intro X f g h p q s e d a b c
    exact changeLaw f g h p q s e d (PicFrame.common f p a).choose
      (PicFrame.common g q b).choose (PicFrame.common h s c).choose
      (PicFrame.common f p a).choose_spec a (PicFrame.common g q b).choose_spec b
      (PicFrame.common h s c).choose_spec c
  refine ⟨r,hr,L,zero,closed,vec,hv,represent,inc,H,hz,glue,normal,sec,sep,fin,k,knat,shift,?_⟩
  exact picTotalProduct C L zero sec U inc H hz cover w glue k knat shift

#print axioms picIdealProduct
end Q484.HeightFull
