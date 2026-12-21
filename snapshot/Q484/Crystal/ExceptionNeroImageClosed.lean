import Q484.Curve.StollScheme

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Q484.Geometry Q484.Curve
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [IsAlgClosed L]
    {A D : Over (Spec (CommRingCat.of L))} [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceImageOfClosedPoints (j : D ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : T ⟶ A, pointSupport A g ∈ Set.range j.left ↔ g ≠ 1) :
    Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ := by
  letI : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have one : (1 : T ⟶ A).left (IsLocalRing.closedPoint L) = pointSupport A 1 :=
    congrArg (1 : T ⟶ A).left
      (Subsingleton.elim (α := ↥(Spec (.of L))) _ (⊥ : PrimeSpectrum L))
  rw [one]
  have hc : IsClosed ({pointSupport A 1} : Set A.left) := by
    change pointSupport A 1 ∈ closedPoints A.left
    rw [← stoll_support_range A]
    exact ⟨1, rfl⟩
  apply Set.Subset.antisymm
  · intro x hx
    change x ≠ pointSupport A 1
    intro eq
    exact (image 1).mp (eq ▸ hx) rfl
  · intro x hx
    by_contra h
    obtain ⟨y, hy, hclosed⟩ := nonempty_inter_closedPoints
      (show (({pointSupport A 1} : Set A.left)ᶜ ∩ (Set.range j.left)ᶜ).Nonempty
        from ⟨x, hx, h⟩)
      (hc.isOpen_compl.isLocallyClosed.inter
        j.left.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed)
    rw [← stoll_support_range A] at hclosed
    obtain ⟨g, rfl⟩ := hclosed
    apply hy.2
    apply (image g).mpr
    intro eq
    exact hy.1 (Set.mem_singleton_iff.mpr (congrArg (pointSupport A) eq))

#print axioms traceImageOfClosedPoints
end Q484.Crystal.NeroFirstCopy
