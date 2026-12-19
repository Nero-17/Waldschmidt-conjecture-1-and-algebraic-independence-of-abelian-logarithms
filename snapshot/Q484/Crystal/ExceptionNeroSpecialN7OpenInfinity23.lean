import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy

theorem traceOpenInfinity23 {L : Type} [Field L]
    {X Y A : Over (Spec (CommRingCat.of L))} [GrpObj A]
    (j : X ⟶ A) (k : Y ⟶ A)
    (cover : Set.range j.left ∪ Set.range k.left = Set.univ)
    (infinity : k.left '' (k.left ⁻¹' Set.range j.left)ᶜ =
      {(1 : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ A).left (IsLocalRing.closedPoint L)}) :
    Set.range j.left =
      {(1 : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ := by
  rw [← infinity]
  ext x
  constructor
  · intro hx
    rintro ⟨y, hy, rfl⟩
    exact hy hx
  · intro hx
    have h : x ∈ Set.range j.left ∪ Set.range k.left := by
      rw [cover]
      exact Set.mem_univ _
    rcases h with h | ⟨y, rfl⟩
    · exact h
    · by_contra hn
      exact hx ⟨y, hn, rfl⟩

#print axioms traceOpenInfinity23
end Q484.Crystal.NeroFirstCopy
