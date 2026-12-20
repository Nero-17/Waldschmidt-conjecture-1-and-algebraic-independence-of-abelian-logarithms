import Q484.HeightComplex.RankArchJointZ
import Q484.Readout.Tower
import Q484.Height.VectorTorsion
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Division
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
variable {L F I : Type} [Field L] [Field F] [Algebra L F] [CharZero F] [Fintype I]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G G₀ : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
    {N : ℕ} [NeZero N]
open Q484.Readout
include joint
theorem rankArchJointTorsion :
    Function.Bijective (torsionProjection N (mapFieldPoints (L:=F) r₀)) := by
  constructor
  · intro a b he
    have h : N • mapFieldPoints r₀ a.val = mapFieldPoints r₀ (0 : schemePoints G (Over.mk (fieldSpecMap L F))) := by
      rw [← map_nsmul,show N • a.val = 0 from a.property]
    exact Subtype.ext ((rankArchJointZ E u₀ r₀ vE joint _ _ h).unique
      ⟨a.property,rfl⟩ ⟨b.property,congrArg Subtype.val he.symm⟩)
  · intro y
    have h : N • y.val = mapFieldPoints r₀ (0 : schemePoints G (Over.mk (fieldSpecMap L F))) :=
      (show N • y.val = 0 from y.property).trans (map_zero _).symm
    obtain ⟨z,hz,_⟩ := rankArchJointZ E u₀ r₀ vE joint _ _ h
    exact ⟨⟨z,hz.1⟩,Subtype.ext hz.2⟩

theorem rankArchJointTower {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra F Ω]
    [IsScalarTower L F Ω] [CharZero Ω]
    (h : Function.Surjective (torsionProjection N (towerPoints L F Ω G₀))) :
    Function.Surjective (torsionProjection N (towerPoints L F Ω G)) := by
  intro y
  obtain ⟨t,ht⟩ := h (torsionProjection N (mapFieldPoints r₀) y)
  obtain ⟨z,hz⟩ := (rankArchJointTorsion E u₀ r₀ vE joint).2 t
  refine ⟨z,(rankArchJointTorsion E u₀ r₀ vE joint).1 ?_⟩
  rw [← ht,← hz]
  apply Subtype.ext
  exact congrArg Additive.ofMul (Category.assoc (towerArrow L F Ω) z.val.toMul r₀)

#print axioms rankArchJointTower
end Q484.Height
