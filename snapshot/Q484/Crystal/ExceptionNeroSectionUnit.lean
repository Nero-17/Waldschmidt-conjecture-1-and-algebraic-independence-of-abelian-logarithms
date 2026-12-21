import Q484.Geometry.ClosedPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Crystal

theorem exceptionNeroSectionUnit {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (.of L))) [LocallyOfFiniteType A.hom] (f : Γ(A.left, ⊤))
    (h : ∀ y : fieldSource L ⟶ A,
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop f) ≠ 0) : IsUnit f := by
  haveI : JacobsonSpace ↥A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  apply RingedSpace.isUnit_of_isUnit_germ A.left.toRingedSpace ⊤ f
  intro x hx
  apply (A.left.mem_basicOpen_top f x).mp
  by_contra hn
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints
    (show Set.Nonempty ((↑(A.left.basicOpen f) : Set A.left)ᶜ) from ⟨x, hn⟩)
    (A.left.basicOpen f).2.isClosed_compl.isLocallyClosed
  obtain ⟨y, rfl⟩ := exists_point_of_closed A z hc
  have hu : IsUnit (y.left.appTop f) := by
    have hh := (isUnit_iff_ne_zero.mpr (h y)).map (Scheme.ΓSpecIso (.of L)).inv.hom
    have he := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id
      (y.left.appTop f)
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at he
    exact he ▸ hh
  apply hz
  change (⊥ : PrimeSpectrum L) ∈ y.left ⁻¹ᵁ A.left.basicOpen f
  rw [Scheme.preimage_basicOpen_top]
  exact (Scheme.basicOpen_of_isUnit _ hu).ge (show (⊥ : PrimeSpectrum L) ∈
    (⊤ : (fieldSource L).left.Opens) from trivial)

end Q484.Crystal
