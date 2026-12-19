import Q484.CrystalFull.TransportModelGridChartEdge20
import Q484.CrystalFull.TransportFreeBaseRel20
import Q484.CrystalFull.TransportArrowMergeClass20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
local notation "Ωm" => KaehlerDifferential.map
theorem pdGridFormTower20 {R X A : Type u} [CommRing R] [CommRing X] [CommRing A]
    [Algebra R X] [Algebra R A] [Algebra X A] [IsScalarTower R X A] (α : Ω[X⁄R]) :
    Ωm R R X A α = freeFormPull (IsScalarTower.toAlgHom R X A) α := by
  refine kahler_add_ext ((Ωm R R X A).restrictScalars R)
    (freeFormPull (IsScalarTower.toAlgHom R X A)) ?_ α
  intro x y
  change Ωm R R X A (x • D R X y) = _
  rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul A x,freeFormPull_pair]
  rfl

theorem pdGridSide20 {R X A B S U D' : Type u} [CommRing R] [CommRing X] [CommRing A]
    [CommRing B] [CommRing S] [CommRing U] [CommRing D']
    [Algebra R X] [Algebra R A] [Algebra R B] [Algebra R S] [Algebra R U] [Algebra R D']
    [Algebra X A] [Algebra A B] [Algebra B S] [Algebra X U]
    [IsScalarTower R X A] [IsScalarTower R A B] [IsScalarTower R B S] [IsScalarTower R X U]
    (α : Ω[X⁄R]) (ω : Ω[D'⁄R]) (f : D' →ₐ[R] U) (s : U) (r : U →ₐ[R] S)
    (comm : r.comp (IsScalarTower.toAlgHom R X U) =
      (IsScalarTower.toAlgHom R B S).comp ((IsScalarTower.toAlgHom R A B).comp
        (IsScalarTower.toAlgHom R X A)))
    (hx : Ωm R R X U α = freeFormPull f ω - D R U s) :
    Ωm R R B S (Ωm R R A B (Ωm R R X A α)) = freeFormPull (r.comp f) ω - D R S (r s) := by
  have e := congrArg (freeFormPull r) hx
  rw [pdGridFormRestrict20,comm,map_sub,freeFormPull_comp,freeFormPull_D] at e
  rw [pdGridFormTower20,pdGridFormTower20,pdGridFormTower20,freeFormPull_comp,
    freeFormPull_comp,AlgHom.comp_assoc]
  exact e
#print axioms pdGridSide20
end Q484.CrystalFull
