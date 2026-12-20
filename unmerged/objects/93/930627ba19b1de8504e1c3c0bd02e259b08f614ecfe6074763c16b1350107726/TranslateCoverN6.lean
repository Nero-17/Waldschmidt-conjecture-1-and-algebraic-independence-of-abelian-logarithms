import Mathlib

namespace Q484.Unnumbered

/-- A group of rational points acting by translations on the underlying
Jacobson space. Only the translation law at rational points is needed. -/
theorem translateCoverN6 {X G : Type*} [TopologicalSpace X] [JacobsonSpace X]
    [AddGroup G] (point : G → X) (translate : G → X ≃ₜ X)
    (rational : ∀ x ∈ closedPoints X, ∃ a, point a = x)
    (law : ∀ a b, translate a (point b) = point (a + b))
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    (⋃ a : G, translate a '' U) = Set.univ := by
  obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints hne ho.isLocallyClosed
  obtain ⟨b, hb⟩ := rational u huc
  have h : IsOpen (⋃ a : G, translate a '' U) :=
    isOpen_iUnion fun a => (translate a).isOpenMap U ho
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (Z := (⋃ a : G, translate a '' U)ᶜ) ⟨x, hx⟩ h.isClosed_compl.isLocallyClosed
  obtain ⟨c, hc⟩ := rational y hyc
  apply hy
  refine Set.mem_iUnion.mpr ⟨c - b, point b, hb.symm ▸ hu, ?_⟩
  rw [law, sub_add_cancel, hc]

#print axioms translateCoverN6
end Q484.Unnumbered

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open AlgebraicGeometry
namespace Q484.Unnumbered
noncomputable section

section
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {A : C} [GrpObj A]

def leftShiftN6 (a : 𝟙_ C ⟶ A) : A ≅ A where
  hom := (toUnit A ≫ a) * 𝟙 A
  inv := (toUnit A ≫ a⁻¹) * 𝟙 A
  hom_inv_id := by simp [comp_mul, GrpObj.comp_inv]
  inv_hom_id := by simp [comp_mul, GrpObj.comp_inv]

theorem leftShiftN6_apply (a b : 𝟙_ C ⟶ A) :
    b ≫ (leftShiftN6 a).hom = a * b := by
  simp [leftShiftN6, comp_mul]
end

universe u
set_option backward.isDefEq.respectTransparency false in
theorem schemeTranslateCoverN6 {K : Type u} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [GrpObj A] [LocallyOfFiniteType A.hom]
    {U : Set A.left} (ho : IsOpen U) (hne : U.Nonempty) :
    (⋃ a : 𝟙_ (Over (Spec (.of K))) ⟶ A, (leftShiftN6 a).hom.left '' U) = Set.univ := by
  letI : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  let f := Over.forget (Spec (.of K))
  let p := IsLocalRing.closedPoint K
  refine translateCoverN6 (G := Additive (𝟙_ (Over (Spec (.of K))) ⟶ A))
    (fun a => a.toMul.left p)
    (fun a => (f.mapIso (leftShiftN6 a.toMul)).schemeIsoToHomeo) ?_ ?_ ho hne
  · intro x hx
    refine ⟨Additive.ofMul (Over.homMk (pointOfClosedPoint A.hom x hx)
      (pointOfClosedPoint_comp A.hom x hx)), ?_⟩
    exact pointOfClosedPoint_apply A.hom x hx p
  · intro a b
    change (b.toMul ≫ (leftShiftN6 a.toMul).hom).left p = (a.toMul * b.toMul).left p
    rw [leftShiftN6_apply]

#print axioms schemeTranslateCoverN6
end
end Q484.Unnumbered
