import Q484.Crystal.InfPoints
import Q484.Curve.StollScheme

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Filter WeierstrassCurve.Affine Q484.Geometry Q484.Curve Q484.Rank
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    (A : Over (Spec (.of L))) [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceSchemeCofiniteOpen
    (points : (T ⟶ A) ≃* Multiplicative V.Point)
    (U : Set V.Point) (hu : U ∈ cofinite) :
    ∃ D : A.left.Opens, (D : Set A.left).Nonempty ∧
      ∀ x : T ⟶ A, pointSupport A x ∈ D ↔ (points x).toAdd ∈ U := by
  classical
  haveI : Infinite V.Point := infinite_affine_points V
  let f : V.Point → A.left := fun t => pointSupport A (points.symm (Multiplicative.ofAdd t))
  have hf : Function.Injective f := fun _ _ h =>
    Multiplicative.ofAdd.injective (points.symm.injective (stoll_support_injective A h))
  have hclosed (x : V.Point) : IsClosed ({f x} : Set A.left) :=
    show f x ∈ closedPoints A.left from
      (stoll_support_range A) ▸ Set.mem_range_self (points.symm (Multiplicative.ofAdd x))
  have cl (s : Set V.Point) (hs : s.Finite) : IsClosed (f '' s) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simp
    | @insert x t _ _ ih =>
      rw [Set.image_insert_eq]
      simpa only [Set.singleton_union] using (hclosed x).union ih
  let D : A.left.Opens := ⟨(f '' Uᶜ)ᶜ, (cl Uᶜ hu).isOpen_compl⟩
  have mem (t : V.Point) : f t ∈ D ↔ t ∈ U := by
    change f t ∉ f '' Uᶜ ↔ t ∈ U
    constructor
    · intro h
      by_contra ht
      exact h ⟨t, ht, rfl⟩
    · rintro ht ⟨y, hy, e⟩
      exact hy ((hf e).symm ▸ ht)
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hu
  refine ⟨D, ⟨f t, (mem t).mpr ht⟩, fun x => ?_⟩
  have eq : f (points x).toAdd = pointSupport A x := by
    change pointSupport A (points.symm (points x)) = _
    rw [points.symm_apply_apply]
  rw [← eq]
  exact mem _

#print axioms traceSchemeCofiniteOpen
end Q484.Crystal.NeroFirstCopy
