import Q484.HeightFull.PicGeoAxisMilne
import Q484.HeightFull.PicGeoAxisCoeff
import Q484.HeightFull.PicTotalProduct
open scoped CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal.WindowTorus
theorem picGeoAxisProductMilne
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : C.points)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (sec : zero ≫ L.hom = 𝟙 _)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ PicGeoPt L.hom a.toMul.left)
    (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
    (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
      (inc i) i.W.ι L.hom)
    (nz : ∀ i : PicGeoPair e b x, ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W →
      i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0)
    (normal : ∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
        (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) =
          picGeoPointCoord L a i.W ha (picGeoLocalPullback (H i)) (vec a g) *
            i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x))
    [GrpObj (picIdealTotal C L zero)] [IsCommMonObj (picIdealTotal C L zero)]
    [IsMonHom (picIdealProj C L zero)]
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (hz : ∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
      homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i)
    (k : ∀ {T : Scheme.{0}} (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T),
      f.good g h → Γ(T, ⊤)ˣ)
    (nat : PicTriNat (picFrameGraph (picTotalEquiv C L zero sec (fun i : PicGeoPair e b x => i.W) inc H hz) k))
    (single : ∀ {T : Scheme.{0}} {a c d v : T ⟶ (picIdealTotal C L zero).left},
      picFrameGraph (picTotalEquiv C L zero sec (fun i : PicGeoPair e b x => i.W) inc H hz) k T a c d → picFrameGraph (picTotalEquiv C L zero sec (fun i : PicGeoPair e b x => i.W) inc H hz) k T a c v → d = v)
    (graph : ∀ X (y z : X ⟶ picIdealTotal C L zero),
      PicTriLocal (picFrameGraph (picTotalEquiv C L zero sec (fun i : PicGeoPair e b x => i.W) inc H hz) k) y.left z.left (y*z).left) :
    PicIdealMilne (C:=C) L zero vec := by
  refine picGeoAxisMilne e b x L zero vec inc H nz normal cover hz
    (picGeoAxisCoeff e b x L zero inc H ?_)
  intro X i o f g y z a c u hy hone hzu
  let W := fun i : PicGeoPair e b x => i.W
  let A : PicFrame (B := C.variety) W X.left := ⟨i,f⟩
  let O : PicFrame (B := C.variety) W X.left := ⟨o,g⟩
  let F : ∀ {T : Scheme.{0}} (s : PicFrame (B := C.variety) W T),
      Γ(T,⊤)ˣ ≃ PicGeoPt (picIdealProj C L zero).left s.base :=
    fun s => picTotalEquiv C L zero sec W inc H hz s
  have coord (s : PicFrame (B := C.variety) W X.left) (v : X ⟶ picIdealTotal C L zero)
      (r : Γ(X.left,⊤)) (h : v.left ≫ (picIdealInc C L zero).left =
        homOfVector s.lift (fun _ : Unit => r) ≫ inc s.index) :
      ∃ t : Γ(X.left,⊤)ˣ, t.val = r ∧ (F s t).val = v.left := by
    have ht : IsUnit r := by
      apply (picGeoChartAvoid L zero sec _ _ (H s.index) (hz s.index) s.lift r).mpr
      rw [← h,← picIdealComplement C L zero]
      rintro _ ⟨q,rfl⟩
      exact ⟨v.left q,rfl⟩
    refine ⟨ht.unit,rfl,(cancel_mono (picIdealInc C L zero).left).mp ?_⟩
    exact (picGeoChartUnit_fac C L zero sec _ _ (H s.index) (hz s.index) s.lift ht.unit).trans h.symm
  obtain ⟨l,hl,yl⟩ := coord A y a hy
  obtain ⟨r,hr,orr⟩ := coord O 1 c hone
  have base : A.good O A := by
    have ha : (y ≫ picIdealProj C L zero).left = A.base := by
      exact (congrArg (fun v => v ≫ (picIdealProj C L zero).left) yl.symm).trans (F A l).property
    have ho : (1 : X ⟶ C.variety).left = O.base := by
      have he : ((1 : X ⟶ picIdealTotal C L zero) ≫ picIdealProj C L zero).left = O.base :=
        (congrArg (fun v => v ≫ (picIdealProj C L zero).left) orr.symm).trans (F O r).property
      rw [MonObj.one_comp] at he
      exact he
    refine ⟨X.hom,y ≫ picIdealProj C L zero,(1 : X ⟶ C.variety),ha,ho,?_⟩
    change ((y ≫ picIdealProj C L zero) * (1 : X ⟶ C.variety)).left = A.base
    rw [mul_one,ha]
  refine ⟨(k A O A base).val,?_⟩
  have calcProd (v : X ⟶ picIdealTotal C L zero) (t : Γ(X.left,⊤)ˣ)
      (ht : (F O t).val = v.left) :
      (y*v).left ≫ (picIdealInc C L zero).left =
        homOfVector f (fun _ : Unit => (k A O A base).val * a * t.val) ≫ inc i := by
    have hm : picFrameGraph F k _ y.left v.left (F A (k A O A base * l * t)).val :=
      ⟨A,O,A,base,l,t,yl,ht,rfl⟩
    have eq := picTriUnique nat single (graph X y v)
      (fun _ => ⟨⊤,by trivial,nat (⊤ : X.left.Opens).ι _ _ _ hm⟩)
    rw [eq,← hl]
    exact picGeoChartUnit_fac C L zero sec _ _ (H i) (hz i) f (k A O A base * l * t)
  constructor
  · rw [← hr]
    exact calcProd 1 r orr
  obtain ⟨s,hs,zs⟩ := coord O z _ hzu
  rw [← hs]
  exact calcProd z s zs

#print axioms picGeoAxisProductMilne
end Q484.HeightFull
