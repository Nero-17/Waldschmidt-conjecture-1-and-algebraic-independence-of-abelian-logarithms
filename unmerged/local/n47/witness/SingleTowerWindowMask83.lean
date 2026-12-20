import Q484.SignedFull.SingleTowerApprox44
namespace Q484.HeightGrid

/-- Choose the receiver mask once per place, outside all matrix and letter indices. -/
theorem singleTowerWindowMask83 {W B G Ξ L : Type} [Fintype G]
    (r : ℝ) (chart : Finset G)
    (valid : W → G → Prop) (keep ok : W → G → Prop)
    (recv : ∀ v, ∃ except : Finset G, chart ⊆ except ∧
      except.card * ⌊r⌋₊^40 ≤ Fintype.card G ∧ ∀ y ∉ except, valid v y)
    (hkeep : ∀ v y, y ∉ chart → valid v y → keep v y)
    (hok : ∀ v y, y ∉ chart → valid v y → ok v y)
    (letter : Ξ → (B × G) → (B × G) → L)
    (err : W → L → G → ℝ) (P : ℝ)
    (window : ∀ v l y, keep v y → ok v y → err v l y ≤ (2:ℝ)^(-40*P)) :
    ∃ except : W → Finset G, (∀ v, chart ⊆ except v) ∧
      (∀ v, (except v).card * ⌊r⌋₊^40 ≤ Fintype.card G) ∧
      ∀ v z (i j : B × G), i.2 ∉ except v →
        err v (letter z i j) i.2 ≤ (2:ℝ)^(-40*P) := by
  choose except sub count good using recv
  refine ⟨except, sub, count, ?_⟩
  intro v z i j hi
  have outside : i.2 ∉ chart := fun h => hi (sub v h)
  exact window v _ _ (hkeep v _ outside (good v _ hi)) (hok v _ outside (good v _ hi))

#print axioms singleTowerWindowMask83
end Q484.HeightGrid
