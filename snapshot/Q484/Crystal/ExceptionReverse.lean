import Q484.JointCrystal.ManyNodeKernel

namespace Q484.Crystal
open Q484.JointCrystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {σ K : Type} [Field K] [CharZero K]

private def reverseVars (σ : Type) :
    Empty ⊕ Slots σ → MvPolynomial (Empty ⊕ Slots σ) ℚ :=
  let U : σ → Frame (MvPolynomial (Empty ⊕ Slots σ) ℚ) :=
    fun s => Matrix.of fun i j => X (.inr (s,i,j))
  Sum.elim Empty.elim (fun t => (U t.1).adjugate t.2.1 t.2.2)

private theorem reverseEval (B : σ → Frame K) (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    aeval (manyEntries Empty.elim B) (aeval (reverseVars σ) p) =
      aeval (manyEntries Empty.elim (fun s => (B s).adjugate)) p := by
  have h : (aeval (manyEntries Empty.elim B) : MvPolynomial (Empty ⊕ Slots σ) ℚ →ₐ[ℚ] K).comp
      (aeval (reverseVars σ)) = aeval (manyEntries Empty.elim (fun s => (B s).adjugate)) := by
    ext i
    rcases i with i | ⟨s,i,j⟩
    · exact i.elim
    · fin_cases i <;> fin_cases j <;>
        simp [reverseVars, manyEntries, Matrix.adjugate_fin_two]
  exact DFunLike.congr_fun h p

theorem exceptionReverse (B : σ → Frame K)
    (test : ∀ p : MvPolynomial (Empty ⊕ Slots σ) ℚ, ∀ a : σ → Fin 5 → ℕ,
      manyAnchorValue p a ≠ 0 → aeval (manyEntries Empty.elim B) p ≠ 0)
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (a : σ → Fin 5 → ℕ)
    (ha : manyAnchorValue p a ≠ 0) :
    aeval (manyEntries Empty.elim (fun s => (B s).adjugate)) p ≠ 0 := by
  let T : σ → Frame ℂ := fun s => fiveShears (fun j => (a s j : ℂ))
  have hd (s : σ) : (T s).adjugate.det = 1 := by
    rw [Matrix.det_adjugate, show (T s).det = 1 from fiveShears_det _, one_pow]
  have hinv : (fun s => (T s).adjugate.adjugate) = T := by
    funext s
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hn : aeval (manyEntries Empty.elim (fun s => (T s).adjugate))
      (aeval (reverseVars σ) p) ≠ 0 := by
    rw [reverseEval, hinv]
    exact ha
  obtain ⟨b,hb⟩ := manyAnchorValue_exists _ _ hd hn
  rw [← reverseEval]
  exact test _ b hb

#print axioms exceptionReverse
end
end Q484.Crystal
