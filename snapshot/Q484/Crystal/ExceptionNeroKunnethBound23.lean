import Q484.Crystal.ExceptionNeroSpecialN7Kunneth

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7KunnethBound23
    [FiniteDimensional K (F.obj (Opposite.op A))]
    [FiniteDimensional K (F.obj (Opposite.op (A ⊗ A)))]
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L)))))))
    (bound : Module.finrank K (F.obj (Opposite.op (A ⊗ A))) ≤
      2 * Module.finrank K (F.obj (Opposite.op A))) :
    LinearMap.range (F.map (fst A A).op).hom ⊔
      LinearMap.range (F.map (snd A A).op).hom = ⊤ := by
  have constant := specialN7Constant F (A := A) point
  have hid : (F.map (𝟙 A).op).hom = LinearMap.id := by
    rw [op_id, F.map_id]
    rfl
  let pair := LinearMap.coprod (F.map (fst A A).op).hom (F.map (snd A A).op).hom
  have hi : Function.Injective pair := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (F.map (fst A A).op).hom a + (F.map (snd A A).op).hom b =
      (F.map (fst A A).op).hom c + (F.map (snd A A).op).hom d at h
    have h₁ := congrArg (F.map (lift (𝟙 A) (1 : A ⟶ A)).op).hom h
    have h₂ := congrArg (F.map (lift (1 : A ⟶ A) (𝟙 A)).op).hom h
    simp only [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← Functor.map_comp, ← op_comp, lift_fst, lift_snd, constant, hid,
      LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add] at h₁ h₂
    exact Prod.ext h₁ h₂
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (by simpa only [Module.finrank_prod, two_mul] using bound)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := pair) he).mp hi
  apply top_unique
  intro z _
  obtain ⟨⟨a,b⟩, hz⟩ := hs z
  exact Submodule.mem_sup.mpr ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, hz⟩

#print axioms specialN7KunnethBound23
end Q484.Crystal.NeroFirstCopy
