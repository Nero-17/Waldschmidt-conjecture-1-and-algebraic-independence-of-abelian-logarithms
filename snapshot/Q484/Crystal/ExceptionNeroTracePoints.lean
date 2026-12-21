import Q484.Crystal.ExceptionNeroTraceScheme

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Filter WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy

noncomputable def tracePointsOfChart {P G : Type} [AddCommGroup P] [Infinite P] [Group G]
    (j : P → G) (zero : j 0 = 1)
    (affine : Set.BijOn j {x | x ≠ 0} {g | g ≠ 1})
    (chord : ∀ x : P, x ≠ 0 → ∀ᶠ y in cofinite, j (x + y) = j x * j y) :
    G ≃* Multiplicative P := by
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      by_cases hx : x = 0
      · subst x
        by_contra hy
        exact (show j y ≠ 1 from affine.mapsTo (show y ≠ 0 from Ne.symm hy)) (h.symm.trans zero)
      by_cases hy : y = 0
      · subst y
        exact ((show j x ≠ 1 from affine.mapsTo hx) (h.trans zero)).elim
      exact affine.injOn hx hy h
    · intro g
      by_cases h : g = 1
      · exact ⟨0,zero.trans h.symm⟩
      obtain ⟨x,_,e⟩ := affine.surjOn h
      exact ⟨x,e⟩
  have law (x : P) : ∀ᶠ y in cofinite, j (x+y) = j x * j y := by
    by_cases hx : x = 0
    · subst x
      simp [zero]
    exact chord x hx
  let e : Multiplicative P ≃ G := Multiplicative.toAdd.trans (Equiv.ofBijective j bij)
  refine MulEquiv.symm { e with map_mul' := ?_ }
  intro a b
  let x := a.toAdd
  let y := b.toAdd
  change j (x+y) = j x * j y
  have inj : Function.Injective (fun z => y + z) := fun _ _ h => add_left_cancel h
  obtain ⟨z,hxy,hy,hx⟩ := ((law (x+y)).and ((law y).and
    (inj.tendsto_cofinite.eventually (law x)))).exists
  suffices h : j (x+y) * j z = (j x * j y) * j z from mul_right_cancel h
  rw [← hxy, add_assoc, hx, hy, _root_.mul_assoc]

#print axioms tracePointsOfChart
end Q484.Crystal.NeroFirstCopy
