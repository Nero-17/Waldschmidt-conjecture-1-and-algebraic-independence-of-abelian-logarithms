import Q484.HeightFull.ActionPolarSource
import Q484.SingleCrystal.WindowLineSections
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))


open Q484.JointCrystal
theorem actionPolarFamily [CharZero K] {I : Type} {J : I → Type}
    (P : ∀ i, J i → BK)
    (T : ∀ i, J i → Over (Spec (.of K))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (π : ∀ i j, T i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)


    (hn : ∀ i j, restrictPoints C.variety (fieldPointArrow K ℂ) (P i j) ≠ 0)
    (D : ∀ i j, ActionPolarSource (π i j) e (-g₃/4) (P i j)) :
    ∃ models : ∀ i j, ActionMilneModel (π i j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)),
      ∀ i j, (models i j).inc = (D i j).inc ∧ (models i j).Uₐ = actionPolarU C (P i j) ∧
      (models i j).L = (D i j).L ∧ HEq (models i j).i (D i j).i ∧ HEq (models i j).eU (D i j).unitFrame.chart ∧
      Mono (D i j).inc ∧ (D i j).inc ≫ π i j = 1 ∧
      (∀ X (y : X ⟶ T i j), y ≫ π i j = 1 → ∃! z, z ≫ (D i j).inc = y) ∧
      (∀ a : C.variety.left, ∃ V : C.variety.left.Opens, a ∈ V ∧
        ∃ s : openSource C.variety V ⟶ T i j, s ≫ π i j = openArrow C.variety V) := by
  choose m h using fun i j => actionPolarSource (π i j) e g₂ g₃ u rep (P i j) (hn i j) (D i j)
  refine ⟨m,?_⟩
  intro i j
  obtain ⟨he,hu,hl,hi,hc⟩ := h i j
  refine ⟨he,hu,hl,hi,hc,?_⟩
  rw [← he]
  obtain ⟨hm,hz,hk⟩ := windowMilneKernel (m i j)
  letI := hm
  refine ⟨hm,hz,?_,windowMilneSections (m i j)⟩
  intro X y hy
  obtain ⟨z,hz⟩ := hk X y hy
  exact ⟨z,hz,fun w hw => (cancel_mono _).mp (hw.trans hz.symm)⟩
#print axioms actionPolarFamily
end Q484.HeightFull
