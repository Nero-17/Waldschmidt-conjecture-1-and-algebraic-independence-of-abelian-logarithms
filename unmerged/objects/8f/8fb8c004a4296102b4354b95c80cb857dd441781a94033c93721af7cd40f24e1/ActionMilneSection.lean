import Q484.HeightFull.ActionMilneModel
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




variable {π : T ⟶ C.variety} [IsMonHom π] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} {r : E}
set_option Elab.async false
set_option maxRecDepth 12000
noncomputable def actionMilneSection (m : ActionMilneModel π e r) :
    vectorOpen C m.Uₐ ⟶ T := by
  letI h_i : IsOpenImmersion m.i.left := m.inst3
  letI h_u : IsOpenImmersion m.eU := m.inst7
  letI h_v : IsOpenImmersion m.eV := m.inst11
  let o := ((actionOriginLift C m.U₀).mp m.hzero).choose
  let u := (action_local_over_unit π m.i m.complement m.charts m.eU m.hU m.zU).exists.choose
  let v := (action_local_over_unit π m.i m.complement m.charts m.eV m.hV m.zV).exists.choose
  exact actionNormalize u (o ≫ v)
#print actionMilneSection
#print axioms actionMilneSection
end Q484.HeightFull
