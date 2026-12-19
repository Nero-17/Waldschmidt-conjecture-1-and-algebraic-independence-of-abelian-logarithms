import Q484.SignedFull.PTActual
import Q484.Signed.SelmerContinuousInputs

namespace Q484.Signed
noncomputable section

variable {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)

/-- Relaxed representatives suffice because localization kills coboundaries. -/
def relaxedLocalization
    (add : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b) :
    ↥(signedCocycles N M ⊓ away) →+ H where
  toFun c := locInf c.val
  map_add' c d := add c.val d.val c.property.1 d.property.1
  map_zero' := by
    have h := add 0 0 (signedCocycles N M).zero_mem (signedCocycles N M).zero_mem
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

set_option maxHeartbeats 1800000 in
theorem signedDualFromRelaxed {J G : Type*} [AddCommGroup J] [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J] [Module (PowerSeries ℤ_[p]) G]
    (tate : J →+ KummerChar H) (perfect : Function.Surjective tate)
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (restriction : G →ₗ[PowerSeries ℤ_[p]] J)
    (pt : Function.Exact restriction
      ((kummerPull (relaxedLocalization away locInf hloc)).comp tate))
    (closed : ∀ i x, (∀ y : H, (∀ z : LinearMap.ker (col i), tate z.val y = 0) →
      tate x y = 0) → col i x = 0) :
    ∀ i z, (∀ b, tate z (selmerStrictLoc away locInf hloc tate (col i) hz b) = 0) ↔
      ∃ m, col i (restriction m) = col i z := by
  intro i z
  have hpt (x : J) : (∀ c, tate x (relaxedLocalization away locInf hloc c) = 0) ↔
      ∃ m, restriction m = x := by
    refine Iff.trans ?_ (pt x)
    exact ⟨fun h => AddMonoidHom.ext h, fun h c => DFunLike.congr_fun h c⟩
  rw [← pt_orthogonal (relaxedLocalization away locInf hloc) tate
    (col i) restriction perfect (closed i) hpt z]
  constructor
  · intro h c hc
    let x : selmerSignedGroup away locInf tate (col i) hloc :=
      ⟨QuotientAddGroup.mk c.val, ⟨c.val, ⟨c.property.1,c.property.2,hc⟩,rfl⟩⟩
    have he := h x
    rw [selmerStrictLoc_apply away locInf hloc tate (col i) hz x c.val c.property.1 rfl] at he
    exact he
  · intro h x
    obtain ⟨b,hb,he⟩ := x.property
    rw [selmerStrictLoc_apply away locInf hloc tate (col i) hz x b hb.1 he]
    exact h ⟨b,hb.1,hb.2.1⟩ hb.2.2

#print axioms signedDualFromRelaxed
end
end Q484.Signed
