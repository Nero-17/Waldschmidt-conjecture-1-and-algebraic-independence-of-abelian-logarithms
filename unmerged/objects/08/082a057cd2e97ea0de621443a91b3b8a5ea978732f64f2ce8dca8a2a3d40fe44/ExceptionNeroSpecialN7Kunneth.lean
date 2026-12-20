import Q484.Crystal.ExceptionNeroSpecialN7Constant

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7KunnethAxes
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L)))))))
    (span : LinearMap.range (F.map (fst A A).op).hom ⊔
      LinearMap.range (F.map (snd A A).op).hom = ⊤) :
    ∀ u v : F.obj (Opposite.op (A ⊗ A)),
      (F.map (lift (𝟙 A) (1 : A ⟶ A)).op).hom u =
      (F.map (lift (𝟙 A) (1 : A ⟶ A)).op).hom v →
      (F.map (lift (1 : A ⟶ A) (𝟙 A)).op).hom u =
      (F.map (lift (1 : A ⟶ A) (𝟙 A)).op).hom v → u = v := by
  have constant := specialN7Constant F (A := A) point
  have hid : (F.map (𝟙 A).op).hom = LinearMap.id := by
    rw [op_id, Functor.map_id]
    rfl
  have decomp (z : F.obj (Opposite.op (A ⊗ A))) :
      ∃ x y : F.obj (Opposite.op A),
        (F.map (fst A A).op).hom x + (F.map (snd A A).op).hom y = z := by
    have hz : z ∈ LinearMap.range (F.map (fst A A).op).hom ⊔
        LinearMap.range (F.map (snd A A).op).hom := by
      rw [span]
      exact Submodule.mem_top
    obtain ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, h⟩ := Submodule.mem_sup.mp hz
    exact ⟨x,y,h⟩
  intro u v
  obtain ⟨x,y,rfl⟩ := decomp u
  obtain ⟨z,w,rfl⟩ := decomp v
  intro h₁ h₂
  simp only [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← Functor.map_comp, ← op_comp, lift_fst, lift_snd, constant, hid,
    LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add] at h₁ h₂
  rw [h₁,h₂]

theorem specialN7Kunneth
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L)))))))
    (span : LinearMap.range (F.map (fst A A).op).hom ⊔
      LinearMap.range (F.map (snd A A).op).hom = ⊤) :
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom :=
  specialN7Axes F (A := A) (specialN7Constant F (A := A) point)
    (specialN7KunnethAxes F (A := A) point span)

#print axioms specialN7Kunneth
end Q484.Crystal.NeroFirstCopy
