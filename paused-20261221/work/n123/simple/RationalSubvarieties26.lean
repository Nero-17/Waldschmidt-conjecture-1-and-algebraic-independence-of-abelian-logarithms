import Q484.Rank.D11Simple

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

/-- Only the subvariety and its inclusion must be defined over the rationals.
The nonzero witness and the points being lifted may be geometric. -/
theorem d11ClosedSimple_iff_rationalSubvarieties26 (A : AbelianVariety ℚ) :
    d11ClosedSimple A ↔
      ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ A.variety) [IsMonHom i],
        IsClosedImmersion i.left →
        (∃ x : B.pointsOver Ω, mapFieldPoints (L := Ω) i x ≠ 0) →
        Function.Surjective (mapFieldPoints (L := Ω) i) := by
  constructor
  · intro simple B i hi closed witness
    obtain ⟨x, hx⟩ := witness
    rcases simple B i closed with trivialImage | fullImage
    · have hm : mapFieldPoints (L := Ω) i x ∈ (mapFieldPoints (L := Ω) i).range :=
        ⟨x, rfl⟩
      rw [trivialImage] at hm
      exact (hx (by simpa using hm)).elim
    · intro y
      change y ∈ (mapFieldPoints (L := Ω) i).range
      rw [fullImage]
      exact AddSubgroup.mem_top y
  · intro simple B i hi closed
    by_cases hn : ∃ x : B.pointsOver Ω, mapFieldPoints (L := Ω) i x ≠ 0
    · right
      apply top_unique
      intro y _
      exact simple B i closed hn y
    · left
      apply bot_unique
      rintro y ⟨x, rfl⟩
      have h : mapFieldPoints (L := Ω) i x = 0 := by
        by_contra hx
        exact hn ⟨x, hx⟩
      exact h

/-- A rational closed abelian subvariety is trivial or its inclusion is
an isomorphism. In the latter case the inverse lifts each geometric point. -/
theorem d11ClosedSimple_of_trivial_or_iso26 (A : AbelianVariety ℚ)
    (simple : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ A.variety) [IsMonHom i],
      IsClosedImmersion i.left → Subsingleton (B.pointsOver Ω) ∨ IsIso i) :
    d11ClosedSimple A := by
  apply (d11ClosedSimple_iff_rationalSubvarieties26 A).mpr
  intro B i hi closed witness
  rcases simple B i closed with trivialB | iso
  · obtain ⟨x, hx⟩ := witness
    exact (hx (by rw [@Subsingleton.elim _ trivialB x 0, map_zero])).elim
  · letI : IsIso i := iso
    intro y
    refine ⟨Additive.ofMul (y.toMul ≫ inv i), ?_⟩
    change Additive.ofMul ((y.toMul ≫ inv i) ≫ i) = y
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] <;> rfl

end Q484.Rank


