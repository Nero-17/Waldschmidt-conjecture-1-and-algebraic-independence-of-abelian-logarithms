import JActualOrdered51
namespace Q484.Perimeter

theorem enumerate51 (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (O : ℝ × ℝ)
    (hf : Set.InjOn f (↑S : Set (ℝ × ℝ))) :
    ∃ p : ℕ → ℝ × ℝ, p 0 = O ∧ boundarySites51 p S.card = insert O (↑S : Set (ℝ × ℝ)) ∧
      (∀ i : ℕ, 0 < i → i ≤ S.card → p i ∈ S) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ S.card → f (p i) < f (p j) := by
  classical
  have hc : (S.image f).card = S.card := Finset.card_image_of_injOn hf
  let e : Fin S.card ↪o ℝ := (S.image f).orderEmbOfFin hc
  have hex (i : Fin S.card) : ∃ x ∈ S, f x = e i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ _)
  choose q hq hval using hex
  have hqi : Function.Injective q := by
    intro i j hij
    apply e.injective
    rw [← hval i,← hval j,hij]
  have himage : Finset.univ.image q = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hq i
    · rw [Finset.card_image_of_injective _ hqi]
      simp
  let p : ℕ → ℝ × ℝ := fun i =>
    if h : 0 < i ∧ i ≤ S.card then q ⟨i-1,by omega⟩ else O
  have hp0 : p 0 = O := by simp [p]
  have hp (i : ℕ) (hi : 0 < i ∧ i ≤ S.card) : p i = q ⟨i-1,by omega⟩ := by
    simp only [p,dif_pos hi]
  have hmem (i : ℕ) (hi : 0 < i) (hle : i ≤ S.card) : p i ∈ S := by
    rw [hp i ⟨hi,hle⟩]
    exact hq _
  refine ⟨p,hp0,?_,hmem,?_⟩
  · ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hir : i < S.card+1 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst i
        exact Or.inl hp0
      · exact Or.inr (hmem i (by omega) (by omega))
    · intro hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact ⟨0,Finset.mem_range.mpr (by omega),hp0.trans hx.symm⟩
      · have hxs : x ∈ Finset.univ.image q := by rw [himage]; exact hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hxs
        refine ⟨i.val+1,Finset.mem_range.mpr (by omega),?_⟩
        rw [hp (i.val+1) (by omega)]
        exact congrArg q (Fin.ext (by simp))
  · intro i j hi hij hj
    rw [hp i (by omega),hp j (by omega),hval,hval]
    apply e.strictMono
    change i-1 < j-1
    omega
end Q484.Perimeter
