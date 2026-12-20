import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.ActionMilneIdentity
import Q484.HeightFull.ActionMilneUnitSpan
import Q484.HeightFull.SchemeFrames
import Q484.HeightFull.ActionMilneIdeals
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




theorem actionMilneRigid (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (law : Q484.JointCrystal.CurveFieldTorusLaw K)
    (e : C.variety.left ⟶ space (Fin 3) K) (r : E)
    (m : ActionMilneModel π e r) :
    ∃ rigid : schemeTorus K Unit ≅ pullback π (1 : Over.mk (𝟙 _) ⟶ C.variety),
      actionKernelIncl π rigid = m.inc ∧
      IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from actionKernelIncl π rigid) ∧
      ActionCartierCharts π (actionKernelIncl π rigid) e r := by
  letI := m.hinc
  letI := m.inst3
  letI := m.inst7
  letI := m.inst11
  letI := m.inst15
  letI := m.inst19
  letI := m.inst20
  letI := m.inst32
  letI := m.inst33
  letI := m.inst34
  letI := m.inst35

  have hid := actionMilneIdentity π m.inc m.sq law m.L m.i m.M m.raw m.one m.axis
  have hne : m.one ≠ 0 := by
    obtain ⟨v,hv,eq⟩ := m.rep 0 0 (map_zero _)
    have eqv : (⟨0,v⟩ : Sigma m.M) = ⟨0,m.one⟩ := m.inj (eq.symm.trans hid)
    have h : v = m.one := eq_of_heq (Sigma.mk.inj eqv).2
    exact h ▸ hv
  obtain ⟨f,_⟩ := actionMilneCoordinate m.M m.dim 0 m.one hne
  have sections := action_local_sections π m.i m.complement m.charts
  have rep : ∀ a, ∃ (v : m.M a) (y : G), v ≠ 0 ∧ y.toMul.left ≫ m.i.left = m.raw a v := by
    intro a
    obtain ⟨x,hx⟩ := local_section_surjective (fieldSpecMap K ℂ) π sections a.toMul
    let y : G := Additive.ofMul x
    have hy : mapFieldPoints (L:=ℂ) π y = a := Additive.toMul.injective hx
    obtain ⟨v,hv,eq⟩ := m.rep y a hy
    exact ⟨v,y,hv,eq⟩
  have hu := actionMilneUnitSpan m.M m.raw m.inj (fun y : G => y.toMul.left ≫ m.i.left)
    f rep m.one hid m.mul m.prod
  exact (actionMilneIdeals π m.inc m.sq law e r m.Uₐ m.U₀ m.U₁ m.hzero m.hpole m.cover
    m.L m.zero m.i m.complement m.charts m.eU m.hU m.zU m.eV m.hV m.zV m.eW m.hW m.zW
    m.M m.dim m.raw m.inj m.one hne m.rep m.mul hu m.prod m.axis m.I m.J m.tensor m.pos m.neg).2
#print axioms actionMilneRigid
end Q484.HeightFull
