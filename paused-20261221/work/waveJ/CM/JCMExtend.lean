import DivActual
import CMTower

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

/-- Extend the chosen first division points without changing the analytic choices. -/
theorem cm_extend_chosen_first_layer
    {I K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
    {A : AbelianVariety K} (milne : A.MilneFiniteFlat)
    (b : A.pointsOver L ≃+ Point (W.baseChange L)) (P : I → W.Point)
    (first : Nat.Primes → I → Point (W.baseChange L))
    (chosen : ∀ l i, l.val • first l i = weierstrassBasePoint W L (P i)) :
    ∃ tower : Nat.Primes → ℕ → I → Point (W.baseChange L),
      (∀ l, tower l 0 = first l) ∧
      (∀ l i, l.val • tower l 0 i = weierstrassBasePoint W L (P i)) ∧
      ∀ l k i, l.val • tower l (k+1) i = tower l k i := by
  have lift : ∀ l : Nat.Primes, ∀ z : Point (W.baseChange L),
      ∃ y, l.val • y = z := fun l z => cm_div_actual milne b l.val l.property.pos z
  choose nextPoint nextPoint_spec using lift
  refine ⟨fun l k i => Nat.rec (motive := fun _ => Point (W.baseChange L))
    (first l i) (fun _ z => nextPoint l z) k, fun _ => rfl, chosen, ?_⟩
  intro l k i
  exact nextPoint_spec l _

end Q484.JointCrystal
