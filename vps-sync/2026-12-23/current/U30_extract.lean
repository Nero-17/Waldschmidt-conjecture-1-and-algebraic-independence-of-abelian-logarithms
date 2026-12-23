import U30_carry
namespace Q484.Perimeter.Digits1513
theorem u30_matching_positive_differences {N : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 N) (hf : ThreeAPFree (F : Set ℕ)) :
    TriangleMatching (4 * N) (2 * N * F.card) := by
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin (2 * N) × ↥F) = 2 * N * F.card by simp)).symm
  let i (a : Fin (2 * N * F.card)) := (e a).1.val
  let d (a : Fin (2 * N * F.card)) := (e a).2.val
  have hi (a) : i a < 2 * N := (e a).1.isLt
  have hd (a) : d a ≤ N := (Finset.mem_Icc.mp (hF (e a).2.property)).2
  have he {a b} (h : i a = i b) (h' : d a = d b) : a = b :=
    e.injective (Prod.ext (Fin.ext h) (Subtype.ext h'))
  refine ⟨fun a => ⟨i a, by have := hi a; omega⟩,
    fun a => ⟨i a + d a, by have := hi a; have := hd a; omega⟩,
    fun a => ⟨i a + 2 * (d a), by have := hi a; have := hd a; omega⟩, ?_⟩
  intro a b c hac hab hbc
  have h₁ : i a = i c := congrArg (@Fin.val (4 * N)) hac
  have h₂ : i a + d a = i b + d b := congrArg Fin.val hab
  have h₃ : i b + 2 * (d b) = i c + 2 * (d c) := congrArg Fin.val hbc
  have h : d a + d b = d c + d c := by omega
  have h' : d a = d c := hf (e a).2.property (e c).2.property (e b).2.property h
  exact ⟨he (by omega) (by omega), he (by omega) (by omega)⟩


theorem u30_extract (d : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 ((2*d)^d) ∧
      d^d ≤ (1 + d * (d-1)^2) * F.card ∧ ThreeAPFree (F : Set ℕ) ∧
      TriangleMatching (4*(2*d)^d) (2*(2*d)^d*F.card) := by
  obtain ⟨F,hF,hsize,hfree⟩ := u30_shifted_layer_free d
  exact ⟨F,hF,hsize,hfree,u30_matching_positive_differences hF hfree⟩
end Q484.Perimeter.Digits1513
