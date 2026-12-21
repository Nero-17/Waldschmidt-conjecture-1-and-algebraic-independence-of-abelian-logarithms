import Q484.Unnumbered20.BoundaryPaperN6

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Perimeter Q484.ExtensionsFull Q484.MovingCompare Q484.Scales
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Readout Real
open scoped Classical

theorem u28_injective_placement {T U : ImageTarget}
    [MetricSpace T.Y] [MetricSpace U.Y]
    (mt : ∀ x y, T.dist x y = dist x y)
    (mu : ∀ x y, U.dist x y = dist x y)
    {S : Type} {q : S → T.Y} {p : S → U.Y}
    (h : ∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) :
    Function.Injective p ↔ Function.Injective q := by
  simp only [mt, mu] at h
  constructor
  · intro hp i j hij
    apply hp
    exact dist_eq_zero.mp ((h i j).trans (dist_eq_zero.mpr hij))
  · intro hq i j hij
    apply hq
    exact dist_eq_zero.mp ((h i j).symm.trans (dist_eq_zero.mpr hij))

theorem u28_ordinary_representative
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane)
    {T : ImageTarget} [MetricSpace T.Y]
    (mt : ∀ x y, T.dist x y = dist x y)
    (metric : ∀ U ∈ targets, ∃ _m : MetricSpace U.Y, ∀ x y, U.dist x y = dist x y)
    {S : Type} [Fintype S] (q : S → T.Y)
    (representative : ∃ U ∈ targets, ∃ p : S → U.Y,
      (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
      ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
        V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V) :
    ∃ U ∈ targets, ∃ p : S → U.Y, U.ordinary ∧
      (Function.Injective p ↔ Function.Injective q) ∧
      (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
      ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
        V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V := by
  obtain ⟨U, hu, p, hd, hc⟩ := representative
  obtain ⟨m, mu⟩ := metric U hu
  letI : MetricSpace U.Y := m
  refine ⟨U, hu, p, ?_, u28_injective_placement mt mu hd, hd, hc⟩
  obtain ⟨R, dr, _, f, hf⟩ := plane.both
  have h : 0 < R.dist (f (0,0)) (f (1,0)) := by rw [hf]; norm_num [cartesianLength]
  exact (data U hu).full.ordinary (positivePlacementSystems dr _ _ h)

end Q484.Unnumbered20
