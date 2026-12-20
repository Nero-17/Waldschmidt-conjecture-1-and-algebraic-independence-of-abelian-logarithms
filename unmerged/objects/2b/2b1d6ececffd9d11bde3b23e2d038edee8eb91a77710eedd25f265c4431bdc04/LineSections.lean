import Q484.HeightFull.IntegralTorus

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Height

variable {J : Type} [Finite J] {T : Scheme.{0}}

/-- The fibre product over T is the product in the slice category. -/
theorem finite_product_local_sections (L : J → Over T) (P : Over T)
    (pr : ∀ j, P ⟶ L j) (fan : IsLimit (Fan.mk (f := L) P pr))
    (sections : ∀ j, ∀ y : T, ∃ U : T.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (L j).left, s ≫ (L j).hom = U.ι) :
    ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ ∃ s : U.toScheme ⟶ P.left, s ≫ P.hom = U.ι := by
  intro y
  choose U hu s hs using fun j => sections j y
  let V : T.Opens := ⟨⋂ j, (U j : Set T), isOpen_iInter_of_finite fun j => (U j).isOpen⟩
  have h (j : J) : V ≤ U j := Set.iInter_subset (fun i => (U i : Set T)) j
  let t (j : J) : Over.mk V.ι ⟶ L j :=
    Over.homMk (T.homOfLE (h j) ≫ s j) (by
      rw [Category.assoc,hs,Scheme.homOfLE_ι]
      rfl)
  let z := Fan.IsLimit.lift fan t
  exact ⟨V,Set.mem_iInter.mpr hu,z.left,Over.w z⟩

variable {O : Type} [CommRing O] {Z X : Over (Spec (.of O))}

/-- The local chart of a line with the zero section removed, over its base open. -/
def PuncturedLineChart (Z : Over (Spec (.of O))) (L : Over Z.left) (U : Z.left.Opens) : Prop :=
  ∃ e : pullback (U.ι ≫ Z.hom) (IntegralTorus.schemeTorus O Unit).hom ≅
      pullback U.ι L.hom,
    e.hom ≫ pullback.fst U.ι L.hom =
      pullback.fst (U.ι ≫ Z.hom) (IntegralTorus.schemeTorus O Unit).hom

theorem PuncturedLineChart.section_exists {L : Over Z.left} {U : Z.left.Opens}
    (chart : PuncturedLineChart Z L U) :
    ∃ s : U.toScheme ⟶ L.left, s ≫ L.hom = U.ι := by
  obtain ⟨e,he⟩ := chart
  let one := IntegralTorus.unitSections O Unit 0
  let u := U.ι ≫ Z.hom
  have hw : (u ≫ one.left) ≫ (IntegralTorus.schemeTorus O Unit).hom = 𝟙 _ ≫ u := by
    rw [Category.assoc,Over.w one]
    change u ≫ 𝟙 _ = _
    simp
  let t := pullback.lift (𝟙 _) (u ≫ one.left) hw.symm
  refine ⟨t ≫ e.hom ≫ pullback.snd U.ι L.hom,?_⟩
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc e.hom,he,
    ← Category.assoc, pullback.lift_fst,Category.id_comp]

theorem punctured_line_product_sections (π : X ⟶ Z)
    (L : J → Over Z.left) (pr : ∀ j, Over.mk π.left ⟶ L j)
    (fan : IsLimit (Fan.mk (f := L) (Over.mk π.left) pr))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ PuncturedLineChart Z (L j) U) :
    ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι := by
  apply finite_product_local_sections L (Over.mk π.left) pr fan
  intro j y
  obtain ⟨U,hu,h⟩ := charts j y
  exact ⟨U,hu,h.section_exists⟩

end Q484.Height
