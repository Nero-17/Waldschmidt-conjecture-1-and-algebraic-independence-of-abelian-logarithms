import JStage1625Deleted
import Q484.Smooth.JetLayers
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem stationJetTerminalBudget {K E ι κ F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (tensor : E →ₗ[K] (F × ↥(jetIndices d J) → K))
    (rowsA : ι → F × ↥(jetIndices d J)) (rowsB : κ → F × ↥(jetIndices d J))
    (hcover : ∀ z, z ∉ Set.range rowsA → z ∉ Set.range rowsB →
      z.2.val ∉ jetIndices d (J-L^k*m))
    (s : Set E) (ha : ∀ x ∈ s, ∀ i, tensor x (rowsA i) = 0)
    (hb : ∀ x ∈ s, ∀ j, tensor x (rowsB j) = 0) :
    R^18 * (finrank K (LinearMap.range tensor) + finrank K (Submodule.span K s)) ≤
      R^18 * finrank K E + Fintype.card F * (jetIndices d J).card := by
  classical
  let tail := jetIndices d J \ jetIndices d (J-L^k*m)
  have ht : R^18 * tail.card ≤ (jetIndices d J).card := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      _ = R^18 * (J * tail.card) := by ring
      _ ≤ R^18 * (d * (L^k*m) * (jetIndices d J).card) :=
        Nat.mul_le_mul_left _ (jet_terminal_ratio d J (L^k*m) hd)
      _ = R^18 * (d * (L^k*m)) * (jetIndices d J).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  let lift : ↥tail ↪ ↥(jetIndices d J) :=
    ⟨fun z => ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩,
      fun _ _ he => Subtype.ext (congrArg (fun z : ↥(jetIndices d J) => z.val) he)⟩
  let bad := (Finset.univ : Finset F) ×ˢ (tail.attach.map lift)
  have hbad : R^18 * bad.card ≤ Fintype.card F * (jetIndices d J).card := by
    unfold bad
    rw [Finset.card_product, Finset.card_univ, Finset.card_map, Finset.card_attach, mul_left_comm]
    exact Nat.mul_le_mul_left _ ht
  have cover : ∀ z, z ∉ Set.range rowsA → z ∉ Set.range rowsB → z ∈ bad := by
    intro z hz hw
    have hz' : z.2.val ∈ tail := Finset.mem_sdiff.mpr ⟨z.2.property,hcover z hz hw⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_map.mpr
      ⟨⟨z.2.val,hz'⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩⟩
  have h := stationRowsMask_deleted_rank_loss tensor rowsA rowsB bad cover s ha hb
  have hh := Nat.mul_le_mul_left (R^18) h
  rw [Nat.mul_add (R^18) (finrank K E)] at hh
  exact hh.trans (Nat.add_le_add_left hbad _)
end Q484.Tensor
