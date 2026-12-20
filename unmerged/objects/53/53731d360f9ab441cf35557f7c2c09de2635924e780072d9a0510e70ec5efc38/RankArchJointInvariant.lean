import Q484.HeightComplex.RankArchJointZ
import Q484.HeightFull.RankArchTorusInvariant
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
local instance : IsMonHom E.projection := isMonHom_of_additive E.projection E.additive
local notation "X" => Over.mk (fieldSpecMap L F)

include joint in
theorem rankArchJointAxisZero (z : killedBy N (schemePoints G X)) (i : I)
    (h : mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) i) (mapFieldPoints r₀ z.val) = 0) :
    mapFieldPoints (vE ≫ Pi.π (fun _ : I => E.total) i) z.val = 0 := by
  apply project_division_injective E (fieldSpecMap L F) (NeZero.pos N)
  · rw [← map_nsmul,show N • z.val = 0 from z.property,map_zero,smul_zero]
  · rw [map_zero,← h]
    symm
    apply Additive.toMul.injective
    change (z.val.toMul ≫ r₀) ≫ u₀ ≫ Pi.π _ i = (z.val.toMul ≫ vE ≫ Pi.π _ i) ≫ E.projection
    rw [Category.assoc,← Category.assoc r₀ u₀,joint.w]
    simp only [Category.assoc,Pi.lift_comp_π]

include joint in
theorem rankArchJointInvariant {C D K : Type} [AddCommGroup D]
    (basis : killedBy N (schemePoints G X) ≃+ D × (C → ZMod N))
    (idx : C → I)
    (axisRow : ∀ b j, mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) (idx j))
      (mapFieldPoints r₀ (basis.symm (0,b)).val) = 0)
    (V : C → schemePoints G X → K) (initialH : C → E.ambientPoints F → K)
    (value : ∀ j a, mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) (idx j))
      (mapFieldPoints r₀ a) ≠ 0 →
      V j a = initialH j (mapFieldPoints (vE ≫ Pi.π (fun _ : I => E.total) (idx j)) a))
    (b : C → ZMod N) (j : C) (a : schemePoints G X)
    (ha : mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) (idx j))
      (mapFieldPoints r₀ a) ≠ 0) :
    V j ((basis.symm (0,b)).val+a) = V j a := by
  have hz := rankArchJointAxisZero E u₀ r₀ vE joint (basis.symm (0,b)) (idx j) (axisRow b j)
  rw [value j ((basis.symm (0,b)).val+a) (by rw [map_add,map_add,axisRow,zero_add]; exact ha),value j a ha,map_add,hz,zero_add]

#print axioms rankArchJointInvariant
end Q484.Height

