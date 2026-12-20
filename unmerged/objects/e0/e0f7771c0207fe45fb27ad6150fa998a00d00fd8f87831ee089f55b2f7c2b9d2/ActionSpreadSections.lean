import Q484.HeightFull.LineSections
import Q484.JointCrystal.CurveFibreSections

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q484.Height Q484.JointCrystal Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem actionSpreadSectionsOpen {R : Type} [CommRing R] {X Z : Over (Spec (.of R))}
    (π : X ⟶ Z) {ι : Type} (V : ι → Scheme) (i : ∀ a, V a ⟶ Z.left)
    [∀ a, IsOpenImmersion (i a)] (cover : ∀ y : Z.left, ∃ a, y ∈ Set.range (i a))
    (sections : ∀ a, ∃ s : V a ⟶ X.left, s ≫ π.left = i a) :
    ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι := by
  intro y
  obtain ⟨a,ha⟩ := cover y
  obtain ⟨s,hs⟩ := sections a
  let U : Z.left.Opens := ⟨Set.range (i a), (i a).isOpenEmbedding.isOpen_range⟩
  have hr : Set.range U.ι ⊆ Set.range (i a) := by rw [U.range_ι]; exact Set.Subset.rfl
  refine ⟨U,ha,IsOpenImmersion.lift (i a) U.ι hr ≫ s,?_⟩
  rw [Category.assoc,hs,IsOpenImmersion.lift_fac]

theorem actionSpreadSectionsFiniteScheme {Y Z : Scheme} [CompactSpace Z] (p : Y ⟶ Z)
    (hs : ∀ y : Z, ∃ U : Z.Opens, y ∈ U ∧ ∃ s : U.toScheme ⟶ Y, s ≫ p = U.ι) :
    ∃ (n : ℕ) (U : Fin n → Z.Opens), (∀ y : Z, ∃ i, y ∈ U i) ∧
      ∀ i, ∃ s : (U i).toScheme ⟶ Y, s ≫ p = (U i).ι := by
  classical
  choose U hu s he using hs
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun y : Z => (U y : Set Z))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  let e := Fintype.equivFin t
  refine ⟨_,fun i => U (e.symm i).val,?_,fun i => ⟨s _,he _⟩⟩
  intro y
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  refine ⟨e ⟨z,hz⟩,?_⟩
  change y ∈ U (e.symm (e ⟨z,hz⟩)).val
  rw [Equiv.symm_apply_apply]
  exact hy

variable {K : Type} [Field K] {X Z : Over (Spec (.of K))}

theorem actionSpreadSectionsFinite (π : X ⟶ Z) [CompactSpace Z.left]
    (hs : curveHasSections π) :
    ∃ (n : ℕ) (U : Fin n → Z.left.Opens), (∀ y : Z.left, ∃ i, y ∈ U i) ∧
      ∀ i, ∃ s : (U i).toScheme ⟶ X.left, s ≫ π.left = (U i).ι := by
  apply actionSpreadSectionsFiniteScheme π.left
  intro y
  obtain ⟨U,hy,s,h⟩ := hs y
  exact ⟨U,hy,s.left,congrArg (fun m => m.left) h⟩

theorem actionSpreadSections (B : Over (Spec (.of K))) [CompactSpace B.left]
    {J : Type} [Finite J] (T : J → Over (Spec (.of K))) (π : ∀ j, T j ⟶ B)
    (X : Over (Spec (.of K))) (p : X ⟶ B)
    (pr : ∀ j, Over.mk p.left ⟶ Over.mk (π j).left)
    (fan : IsLimit (Fan.mk (f := fun j => Over.mk (π j).left) (Over.mk p.left) pr))
    (hs : ∀ j, curveHasSections (π j)) :
    ∃ (n : ℕ) (U : Fin n → B.left.Opens), (∀ y : B.left, ∃ i, y ∈ U i) ∧
      ∀ i, ∃ s : (U i).toScheme ⟶ X.left, s ≫ p.left = (U i).ι := by
  apply actionSpreadSectionsFiniteScheme p.left
  apply finite_product_local_sections (fun j => Over.mk (π j).left) (Over.mk p.left) pr fan
  intro j y
  obtain ⟨U,hy,s,h⟩ := hs j y
  exact ⟨U,hy,s.left,congrArg (fun m => m.left) h⟩

#print axioms actionSpreadSectionsOpen
#print axioms actionSpreadSectionsFiniteScheme
#print axioms actionSpreadSectionsFinite
#print axioms actionSpreadSections
end Q484.HeightFull
