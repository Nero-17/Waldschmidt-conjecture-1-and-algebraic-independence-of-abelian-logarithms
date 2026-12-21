import Q484.CrystalFull.LiftReduction
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial
set_option maxHeartbeats 3500000

theorem actualTranslatedCover {R k : Type*} [CommRing R] [Field k] [DecidableEq k]
    (red : R →+* k) (D : WeierstrassCurve k) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map red ∘ U) b) (x : D.toAffine.Point) :
    ∃ y : D.toAffine.Point, ∀ z ∈ ({y,x+y} : Set D.toAffine.Point),
      z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
        eval (affineCoords D.toAffine z) (MvPolynomial.map red (U (true,j))) ≠ 0 ∧
        affineCoords D.toAffine (b z) j =
          eval (affineCoords D.toAffine z) (MvPolynomial.map red (U (false,j))) /
          eval (affineCoords D.toAffine z) (MvPolynomial.map red (U (true,j))) := by
  let good := fun z => onGraph D.toAffine (fun j => MvPolynomial.map red (U (false,j)))
    (fun j => MvPolynomial.map red (U (true,j))) z (b z)
  have h : ∀ᶠ z in cofinite, good z := gb
  have shift : ∀ᶠ y in cofinite, good (x+y) := by
    change Set.Finite {y : D.toAffine.Point | ¬ good (x+y)}
    have fin : Set.Finite {y : D.toAffine.Point | ¬ good y} := h
    exact fin.preimage ((show Set.InjOn (fun y => x+y) Set.univ from
      fun _ _ _ _ he => add_left_cancel he).mono (Set.subset_univ _))
  obtain ⟨y,hy,hxy⟩ := (h.and shift).exists
  refine ⟨y,?_⟩
  intro z hz
  have hz' : good z := by
    rcases Set.mem_insert_iff.mp hz with rfl | hsingle
    · exact hy
    · rw [Set.mem_singleton_iff.mp hsingle]
      exact hxy
  exact ⟨hz'.1,hz'.2.2.1,fun j => ⟨hz'.2.1 j,hz'.2.2.2 j⟩⟩
end Q484.CrystalFull
