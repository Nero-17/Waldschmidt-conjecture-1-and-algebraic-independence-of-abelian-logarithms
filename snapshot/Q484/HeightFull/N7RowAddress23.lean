import Q484.HeightFull.N7PlaceRowsActual

namespace Q484.HeightFull

open Finset

theorem n7RowAddress23 {G V : Type} [DecidableEq G]
    (left : Finset G) (addr₁ : Equiv.Perm G) (addr₂ : V → Equiv.Perm G)
    (except : Finset G) :
    let right := fun v => left.map (addr₁.trans (addr₂ v).symm).toEmbedding
    (∀ v, left.map addr₁.toEmbedding = (right v).map (addr₂ v).toEmbedding) ∧
    (∀ v, (left.filter fun x => addr₁ x ∉ except).map addr₁.toEmbedding =
      ((right v).filter fun y => addr₂ v y ∉ except).map (addr₂ v).toEmbedding) := by
  intro right
  have same (v : V) : left.map addr₁.toEmbedding = (right v).map (addr₂ v).toEmbedding := by
    ext x
    simp [right, mem_map]
    constructor
    · exact fun h => ⟨addr₁.symm x, h, addr₁.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
  refine ⟨same, ?_⟩
  intro v
  ext x
  have h := Finset.ext_iff.mp (same v) x
  simp only [mem_map] at h
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    obtain ⟨b, hb, he⟩ := h.mp ⟨a, ha, rfl⟩
    exact ⟨b, ⟨hb, by change (addr₂ v).toEmbedding b ∉ except; rw [he]; exact hn⟩, he⟩
  · rintro ⟨b, ⟨hb, hn⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := h.mpr ⟨b, hb, rfl⟩
    exact ⟨a, ⟨ha, by change addr₁.toEmbedding a ∉ except; rw [he]; exact hn⟩, he⟩

#print axioms n7RowAddress23
end Q484.HeightFull
