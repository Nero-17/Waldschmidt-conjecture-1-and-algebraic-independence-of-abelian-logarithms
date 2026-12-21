import JYTowerOrbit
namespace Q484.HeightGrid
open scoped Classical

variable {B D I S : Type} [Fintype B] [Fintype I]

private theorem outsideDeletedRows (deleted : B → Finset D)
    (rows : B → D → Finset I) (regular : S → B → D → I → Prop)
    (one : ∀ b, ∀ x ∈ deleted b, (rows b x).card ≤ 1)
    (good : ∀ b, ∀ x ∈ deleted b, ∀ i, i ∉ rows b x → ∀ u, regular u b x i) :
    ∃ bad : Finset I, bad.card ≤ (∑ b, (deleted b).card) ∧
      ∀ i ∉ bad, ∀ u b, ∀ x ∈ deleted b, regular u b x i := by
  refine ⟨_, towerDeletedRows deleted rows one, ?_⟩
  intro i hi u b x hx
  refine good b x hx i ?_ u
  intro h
  exact hi (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨x, hx, h⟩⟩)

theorem finiteDeletedRegular {G : Type} [AddCommGroup G]
    (deleted : B → Finset D) (proj : B → I → G) (center : B → D → G)
    (inj : ∀ b, Function.Injective (proj b)) (N : ℕ)
    (tors : ∀ b i j, N • (proj b i - proj b j) = 0)
    (H : B → AddSubgroup G) (free : ∀ b, ∀ z ∈ H b, N • z = 0 → z = 0)
    (regular : S → B → D → I → Prop)
    (good : ∀ b, ∀ x ∈ deleted b, ∀ i, proj b i - center b x ∉ H b →
      ∀ u, regular u b x i) :
    ∃ bad : Finset I, bad.card ≤ (∑ b, (deleted b).card) ∧
      ∀ i ∉ bad, ∀ u b, ∀ x ∈ deleted b, regular u b x i := by
  refine outsideDeletedRows deleted
    (fun b x => Finset.univ.filter (fun i => proj b i - center b x ∈ H b))
    regular (fun b x _ => towerFiniteOrbitRows (proj b) (inj b) N (tors b)
      (H b) (free b) (center b x)) ?_
  intro b x hx i hi
  exact good b x hx i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

theorem archDeletedRegular {X : Type} [PseudoMetricSpace X]
    (deleted : B → Finset D) (proj : B → I → X) (center : B → D → X)
    (δ : B → ℝ) (N : ℝ)
    (sep : ∀ b i j, i ≠ j → δ b / N ≤ dist (proj b i) (proj b j))
    (regular : S → B → D → I → Prop)
    (good : ∀ b, ∀ x ∈ deleted b, ∀ i,
      δ b / (2 * N) ≤ dist (proj b i) (center b x) → ∀ u, regular u b x i) :
    ∃ bad : Finset I, bad.card ≤ (∑ b, (deleted b).card) ∧
      ∀ i ∉ bad, ∀ u b, ∀ x ∈ deleted b, regular u b x i := by
  refine outsideDeletedRows deleted
    (fun b x => Finset.univ.filter (fun i => dist (proj b i) (center b x) < δ b / (2 * N)))
    regular (fun b x _ => towerArchOrbitRows (proj b) (center b x) (δ b) N (sep b)) ?_
  intro b x hx i hi
  exact good b x hx i (le_of_not_gt fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

#print axioms finiteDeletedRegular
#print axioms archDeletedRegular
end Q484.HeightGrid
