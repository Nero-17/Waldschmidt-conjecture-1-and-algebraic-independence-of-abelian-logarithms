import JV10ShiftWord1720
import JStage1631JetBudget
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2600000

theorem n5_recovery002_rowsB {K E Register Shift F ι : Type*}
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype F]
    (box : Submodule K E) (coupling : Bool → Module.End K E)
    (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)
    (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K box)
    (d J L k m : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (tensor : box →ₗ[K] (F × ↥(jetIndices d J) → K))
    (rowsA : ι → F × ↥(jetIndices d J)) (rowsB : Fin s → F × ↥(jetIndices d J))
    (cover : ∀ z, z ∉ Set.range rowsA → z ∉ Set.range rowsB →
      z.2.val ∉ jetIndices d (J-L^k*m))
    (read : Fin s → E →ₗ[K] K)
    (row : ∀ x : box, ∀ i, tensor x (rowsB i) =
      read i (box.subtype (correction i x) + ∑ j, weight i j •
        ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x))) :
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3*R+1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3*R+1)^s ∧
      (∀ x : box, ∀ i, tensor x (rowsB i) = read i (box.subtype ((∑ j, term i j) x))) ∧
      ∀ T : Set box, (∀ x ∈ T, ∀ i, tensor x (rowsA i) = 0) →
        (∀ x ∈ T, ∀ i, read i (box.subtype ((∑ j, term i j) x)) = 0) →
        R^18 * (finrank K (LinearMap.range tensor) + finrank K (Submodule.span K T)) ≤
          R^18 * finrank K box + Fintype.card F * (jetIndices d J).card := by
  obtain ⟨term,eval,card⟩ := embedStation1720 box coupling shift hc hs R s count hn word weight correction
  have hr (x : box) (i : Fin s) : tensor x (rowsB i) = read i (box.subtype ((∑ j, term i j) x)) :=
    (row x i).trans (congrArg (read i) (eval i x).symm)
  refine ⟨term,?_,card,hr,?_⟩
  · intro i
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right (hn i) 1
  · intro T ha hb
    exact stationJetTerminalBudget d J L k m R hd hJ hbudget tensor rowsA rowsB cover T ha
      (fun x hx i => (hr x i).trans (hb x hx i))
end Q484.Tensor
