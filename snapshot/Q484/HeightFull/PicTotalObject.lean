import Q484.HeightFull.PicTotalLaws
import Q484.HeightFull.PicGeoLiftOrigin
import Q484.HeightFull.PicTotalGroup
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {T : Scheme.{0}}

variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    {J : Type*} (W : J → C.variety.left.Opens)
    (j : ∀ i, 𝔸(Unit; (W i).toScheme) ⟶ L.left)
    (H : ∀ i, IsPullback (𝔸(Unit; (W i).toScheme) ↘ (W i).toScheme) (j i) (W i).ι L.hom)
    (hz : ∀ i, (W i).ι ≫ zero =
      homOfVector (𝟙 (W i).toScheme) (fun _ : Unit => 0) ≫ j i)



local notation "F" => PicFrame (B := C.variety) W
local notation "G" => picIdealTotal C L zero
local notation "π" => picIdealProj C L zero

theorem picTotalObject (cover : ∀ q : C.variety.left, ∃ i, q ∈ W i)
    (w : ∀ i l, Γ((W i ⊓ W l : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (glue : ∀ i l, picGeoGlueSwap (W i) (W l) (w i l) ≫ picGeoGlueFirst (W l) (W i) ≫ j l =
      picGeoGlueFirst (W i) (W l) ≫ j i)
    (k : ∀ {X : Scheme.{0}} (f g h : F X), f.good g h → Γ(X, ⊤)ˣ)
    (knat : ∀ {X Y : Scheme.{0}} (u : Y ⟶ X) (f g h : F X)
      (e : f.good g h), k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u e) =
        picGeoGlueUnit u (k f g h e))
    (shift : ∀ {X : Scheme.{0}} (f g h p q r : F X)
      (e : f.good g h) (d : p.good q r) (a : f.base = p.base)
      (b : g.base = q.base) (c : h.base = r.base),
      k p q r d * picFrameDelta w f p a * picFrameDelta w g q b =
        picFrameDelta w h r c * k f g h e)
    (p : ∀ X : Over (Spec (.of K)), (X ⟶ G) → (X ⟶ G) → (X ⟶ G))
    (pnat : ∀ {X Y : Over (Spec (.of K))} (u : Y ⟶ X) (x y : X ⟶ G),
      u ≫ p X x y = p Y (u ≫ x) (u ≫ y))
    (base : ∀ X (x y : X ⟶ G), p X x y ≫ π = (x ≫ π) * (y ≫ π))
    (bij : ∀ X (x : X ⟶ G), Function.Bijective (p X x))
    (graph : ∀ X (x y : X ⟶ G), PicTriLocal
      (picFrameGraph (picTotalEquiv C L zero sec W j H hz) k) x.left y.left (p X x y).left) :
    ∃ (_ : GrpObj G) (_ : IsCommMonObj G), IsMonHom π ∧
      ∀ X (x y : X ⟶ G), x * y = p X x y := by
  let E : ∀ {X : Scheme.{0}} (f : F X), Γ(X, ⊤)ˣ ≃ PicGeoPt (π).left f.base :=
    fun f => picTotalEquiv C L zero sec W j H hz f
  have nat : PicTriNat (picFrameGraph E k) :=
    picFrameGraph_nat E k (fun u f a =>
      picGeoChartUnit_pre C L zero sec _ _ _ _ f.lift u a) knat
  have one {X : Scheme.{0}} {x y z : X ⟶ (G).left} (m : picFrameGraph E k X x y z) :=
    picFrameSingle E k w (fun f g e a => picTotalFrameChange C L zero sec W j H hz w glue f g e a) shift m
  have ratio (X : Over (Spec (.of K))) (x y : X ⟶ G) (eq : x ≫ π = y ≫ π) :
      ∃ u : Γ(X.left, ⊤)ˣ, PicGeoRatioSpec E x.left y.left u :=
    (picGeoConstantRatio E (fun u f a => picGeoChartUnit_pre C L zero sec _ _ _ _ f.lift u a)
      (fun f g e => ⟨picFrameDelta w f g e,picTotalFrameChange C L zero sec W j H hz w glue f g e⟩)
      cover x.left y.left (congrArg Over.Hom.left eq)).exists
  have same {X : Over (Spec (.of K))} (x y : X ⟶ G) {u : Γ(X.left, ⊤)ˣ}
      (h : PicGeoRatioSpec E x.left y.left u) : x ≫ π = y ≫ π := by
    apply Over.OverMorphism.ext
    change x.left ≫ (π).left = y.left ≫ (π).left
    apply Scheme.hom_ext_of_forall
    intro t
    obtain ⟨V,ht,_,f,a,ha,_⟩ := picGeoRatioTestLocal E x.left x.left cover rfl t
    have hy := h _ V.ι f a ha
    refine ⟨V,ht,?_⟩
    rw [← Category.assoc,← Category.assoc,← ha,← hy,(E f a).property,(E f _).property]
  obtain ⟨a,ha⟩ := picGeoLiftOrigin E cover
  have laws := picTotalLaws C E cover ratio a ha p pnat base (by
    intro X x x' y y' u v h h'
    obtain ⟨r,hr⟩ := ratio X (p X x y) (p X x' y')
      (by rw [base,base,same x x' h,same y y' h'])
    have eq := picFrameRatioProduct E k nat (fun g d => (one g).1 _ d)
      (graph X x y) (graph X x' y') h h' hr
    rw [← eq]
    exact hr)
  exact picTotalGroup π (picGeoLiftUnit a) p pnat base laws.1 laws.2 bij

#print axioms picTotalObject
end Q484.HeightFull
