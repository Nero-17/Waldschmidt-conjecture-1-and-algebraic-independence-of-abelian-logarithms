import Q484.JointCrystal.ManyNodeKernel

namespace Q484.Crystal
open Q484.JointCrystal Q484.CrystalFull MvPolynomial
variable {σ K : Type} [Field K] [CharZero K]

private def transposeSlots (σ : Type) : Empty ⊕ Slots σ → Empty ⊕ Slots σ :=
  Sum.elim Empty.elim (fun t => .inr (t.1, t.2.2, t.2.1))

private theorem transposeEval (B : σ → Frame K) (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    aeval (manyEntries Empty.elim B) (rename (transposeSlots σ) p) =
      aeval (manyEntries Empty.elim (fun s => (B s).transpose)) p := by
  have h : (aeval (manyEntries Empty.elim B) : MvPolynomial (Empty ⊕ Slots σ) ℚ →ₐ[ℚ] K).comp
      (rename (transposeSlots σ)) = aeval (manyEntries Empty.elim (fun s => (B s).transpose)) := by
    ext i
    rcases i with i | ⟨s,i,j⟩
    · exact i.elim
    · simp [transposeSlots, manyEntries]
  exact DFunLike.congr_fun h p

/-- Convert the comparison of columns of forms to the comparison acting
on coefficient columns, with the same rational anchor tests. -/
theorem exceptionTranspose (B : σ → Frame K)
    (test : ∀ p : MvPolynomial (Empty ⊕ Slots σ) ℚ, ∀ a : σ → Fin 5 → ℕ,
      manyAnchorValue p a ≠ 0 → aeval (manyEntries Empty.elim B) p ≠ 0)
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (a : σ → Fin 5 → ℕ)
    (ha : manyAnchorValue p a ≠ 0) :
    aeval (manyEntries Empty.elim (fun s => (B s).transpose)) p ≠ 0 := by
  let T : σ → Frame ℂ := fun s => fiveShears (fun j => (a s j : ℂ))
  have hd (s : σ) : (T s).transpose.det = 1 := by
    rw [Matrix.det_transpose]
    exact fiveShears_det _
  have hn : aeval (manyEntries Empty.elim (fun s => (T s).transpose))
      (rename (transposeSlots σ) p) ≠ 0 := by
    rw [transposeEval]
    exact ha
  obtain ⟨b,hb⟩ := manyAnchorValue_exists _ _ hd hn
  rw [← transposeEval]
  exact test _ b hb

#print axioms exceptionTranspose
end Q484.Crystal
