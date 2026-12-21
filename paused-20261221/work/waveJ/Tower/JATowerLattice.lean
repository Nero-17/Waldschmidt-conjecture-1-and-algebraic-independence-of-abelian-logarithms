import JZTowerMin

namespace Q484.HeightGrid
open scoped Classical

theorem towerDiscreteLatticeOpen {E : Type} [NormedAddCommGroup E]
    (L : AddSubgroup E) [DiscreteTopology L] :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ ∀ v ∈ L, v ∈ U → v = 0 := by
  have h : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨U, ho, he⟩ := (show ∃ U : Set E, IsOpen U ∧ (Subtype.val ⁻¹' U : Set L) = {0} from h)
  refine ⟨U, ho, ?_, ?_⟩
  · change (0 : L) ∈ (Subtype.val ⁻¹' U : Set L)
    rw [he]
    exact Set.mem_singleton _
  · intro v hv hu
    have hm : (⟨v, hv⟩ : L) ∈ (Subtype.val ⁻¹' U : Set L) := hu
    rw [he] at hm
    exact congrArg (fun x : L => (x : E)) (Set.mem_singleton_iff.mp hm)

theorem towerDiscreteDeletedRows {B I D : Type} [Fintype B] [Fintype I]
    (E X : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [∀ b, PseudoMetricSpace (X b)] (lattice : ∀ b, AddSubgroup (E b))
    [∀ b, DiscreteTopology (lattice b)] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (proj : ∀ b, I → X b) (deleted : B → Finset D)
      (point : ∀ b, D → X b) (N : ℝ), 0 < N →
      (∀ b i j, i ≠ j → ∃ v : E b, ‖v‖ = dist (proj b i) (proj b j) ∧
        N • v ∈ lattice b ∧ N • v ≠ 0) →
      (Finset.univ.biUnion (fun b => (deleted b).biUnion (fun x =>
        Finset.univ.filter (fun i => dist (proj b i) (point b x) < δ / (2 * N))))).card ≤
        ∑ b, (deleted b).card := by
  obtain ⟨δ, hδ, hrows⟩ := towerArchCommonRows (I := I) E X lattice
    (fun b => towerDiscreteLatticeOpen (lattice b))
  refine ⟨δ, hδ, ?_⟩
  intro proj deleted point N hN liftDiff
  exact towerDeletedRows deleted (fun b x =>
    Finset.univ.filter (fun i => dist (proj b i) (point b x) < δ / (2 * N)))
    (fun b x _ => hrows b (proj b) (point b x) N hN (liftDiff b))

end Q484.HeightGrid
