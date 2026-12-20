import Q484.HeightFull.PicIdealProduct
import Q484.HeightFull.PicIdealFinish
import Q484.HeightFull.PicGeoAxisProductMilne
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
variable {K : Type} [Field K] [NumberField K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picIdealFromGroup (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    (x : C.points)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ PicGeoPt L.hom a.toMul.left)
    (hv : ∀ a, (vec a 0).val = a.toMul.left ≫ zero)
    (represent : PicGeoRepresent e b x L zero vec)
    (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
    (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
      (inc i) i.W.ι L.hom)
    (hz : ∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
      homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i)
    (w : ∀ i j : PicGeoPair e b x, Γ((i.W ⊓ j.W : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (glue : ∀ i j : PicGeoPair e b x, picGeoGlueSwap i.W j.W (w i j) ≫
      picGeoGlueFirst j.W i.W ≫ inc j = picGeoGlueFirst i.W j.W ≫ inc i)
    (normal : ∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
      (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) = picGeoPointCoord L a i.W ha
        (picGeoLocalPullback (H i)) (vec a g) * i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x))
    (sec : zero ≫ L.hom = 𝟙 C.variety.left)
    (k : ∀ {X : Scheme.{0}} (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) X), f.good g h → Γ(X, ⊤)ˣ)
    (knat : ∀ {X Y : Scheme.{0}} (u : Y ⟶ X) (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) X)
      (e : f.good g h), k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u e) =
        picGeoGlueUnit u (k f g h e))
    (shift : ∀ {X : Scheme.{0}} (f g h p q r : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) X)
      (e : f.good g h) (d : p.good q r) (a : f.base = p.base)
      (b : g.base = q.base) (c : h.base = r.base),
      k p q r d * picFrameDelta w f p a * picFrameDelta w g q b =
        picFrameDelta w h r c * k f g h e)
    (p : ∀ X : Over (Spec (.of K)), (X ⟶ picIdealTotal C L zero) →
      (X ⟶ picIdealTotal C L zero) → (X ⟶ picIdealTotal C L zero))
    (graph : ∀ X (y z : X ⟶ picIdealTotal C L zero), PicTriLocal
      (picFrameGraph (picTotalEquiv C L zero sec (fun i : PicGeoPair e b x => i.W) inc H hz) k)
      y.left z.left (p X y z).left)
    (groupLaw : ∃ (_ : GrpObj (picIdealTotal C L zero)) (_ : IsCommMonObj (picIdealTotal C L zero)),
      IsMonHom (picIdealProj C L zero) ∧ ∀ X (y z : X ⟶ picIdealTotal C L zero), y * z = p X y z) :
    PicIdealRealization e b x := by
  obtain ⟨group,comm,mon,mul⟩ := groupLaw
  letI := group
  letI := comm
  letI := mon
  refine ⟨L,zero,inferInstance,vec,hv,represent,?_⟩
  let U := fun i : PicGeoPair e b x => i.W
  let F : ∀ {X : Scheme.{0}} (f : PicFrame (B := C.variety) U X),
      Γ(X, ⊤)ˣ ≃ PicGeoPt (picIdealProj C L zero).left f.base :=
    fun f => picTotalEquiv C L zero sec U inc H hz f
  apply picGeoAxisProductMilne e b x L zero sec vec inc H (picGeoPairNe e b u rep x) normal cover hz k
  · exact picFrameGraph_nat F k (fun v f a =>
      picGeoChartUnit_pre C L zero sec _ _ _ _ f.lift v a) knat
  · intro T a c d v m n
    exact (picFrameSingle F k w (fun f g h a =>
      picTotalFrameChange C L zero sec U inc H hz w glue f g h a) shift m).1 v n
  · intro X y z
    rw [mul X y z]
    exact graph X y z

#print axioms picIdealFromGroup
end Q484.HeightFull
