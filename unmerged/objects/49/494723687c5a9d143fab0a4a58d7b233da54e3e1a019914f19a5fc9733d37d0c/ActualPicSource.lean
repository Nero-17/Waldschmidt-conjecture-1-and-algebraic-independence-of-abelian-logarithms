import Q484.HeightFull.PicTotalObject
import Q484.HeightFull.PicIdealFromGroup
import Q484.HeightFull.PicIdealProduct
import Q484.HeightFull.PicIdealFinish
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open Q484.Signed Q484.HeightGrid Q484.Crystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

def ActualPolarCube (g₂ g₃ : K) : Prop :=
  ∀ [(markedShort g₂ g₃).IsElliptic] {C : AbelianVariety K}
      (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e],
      e ≫ projection (Fin 3) K = C.variety.hom →
      Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) →
      letI := markedArchElliptic g₂ g₃
      ∀ u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
      (∀ y : C.pointsOver ℂ,
        ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
        tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
        ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
          ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
      ∀ x : C.points, x ≠ 0 →
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e (markedShort g₂ g₃).a₆ →
      (∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e (markedShort g₂ g₃).a₆,
        (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
        IsDomain Γ((vectorOpen C V).left, ⊤) ∧
        (vectorOpenLE C h).left.appTop (actionPolarParam e (markedShort g₂ g₃).a₆) ≠ 0) →
      ∀ r : ∀ i j : PicGeoIdeal e (markedShort g₂ g₃).a₆,
        Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ,
      (∀ i j : PicGeoIdeal e (markedShort g₂ g₃).a₆,
        (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
        (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * (r i j).val) →
      PicIdealCube65 x r

theorem actualPicSource (g₂ g₃ : K) (source : ActualPolarCube g₂ g₃) :
    RankStopPicSource K g₂ g₃ := by
  apply picIdealFinish g₂ g₃
  intro elliptic C e closed he image
  letI := markedArchElliptic g₂ g₃
  intro u rep x hx origin regular
  let a := (markedShort g₂ g₃).a₄
  let b := (markedShort g₂ g₃).a₆
  obtain ⟨r,hr,L,zero,hzero,vec,hv,represent,inc,H,hz,glue,normal⟩ :=
    picTotalActual e a b he image origin regular u rep x
  have cover := picGeoPairCover e a b he image origin regular x
  have props : zero ≫ L.hom = 𝟙 C.variety.left ∧ IsSeparated L.hom ∧
      LocallyOfFiniteType L.hom ∧ IsClosedImmersion zero := by
    apply picGeoClosed (L := L) (zero := zero)
    intro y
    obtain ⟨i,hi⟩ := cover y
    obtain ⟨R,hR,_⟩ := represent i.V i.Z i.s i.t i.f i.g i.hf i.hg i.hs i.ht i.W i.h i.k
    exact ⟨i.W,hi,_,_,R,hR⟩
  obtain ⟨sec,sep,fin,_⟩ := props
  have cube := source e he image u rep x hx origin regular r hr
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
  obtain ⟨p,pnat,base,bij,graph⟩ := picTotalProduct C L zero sec U inc H hz cover w glue k knat shift
  letI := hzero
  have groupLaw := picTotalObject C L zero sec
    (fun i : PicGeoPair e (markedShort g₂ g₃).a₆ x => i.W) inc H hz cover
    (picTotalRatio r) glue k knat shift p pnat base bij graph
  exact picIdealFromGroup e _ x u rep cover L zero vec hv represent inc H hz
    (picTotalRatio r) glue normal sec k knat shift p graph groupLaw

#print axioms actualPicSource
end Q484.HeightFull


