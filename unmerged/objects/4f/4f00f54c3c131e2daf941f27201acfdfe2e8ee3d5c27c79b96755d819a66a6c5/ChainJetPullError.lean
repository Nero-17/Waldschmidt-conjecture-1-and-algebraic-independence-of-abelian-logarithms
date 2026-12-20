import Q484.SingleCrystal.ChainMarkSplit
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Arch Q484.Compression Matrix
open scoped Classical Kronecker Fin.CommRing
noncomputable section
set_option maxHeartbeats 900000

theorem curveJetPullError {F I X T Y : Type} [Field F] [Fintype I] [Fintype T] [Fintype X]
    [Fintype Y] [DecidableEq I] [DecidableEq T] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ I × ↥S) (split : I ≃ T × X)
    (src : I → X) (hs : ∀ i, (split i).2 = src i)
    (U : Matrix (X × ↥S) (X × ↥S) F) (V : Matrix Y Y F)
    (jet : ∃ a, V = shiftedJet S idx 1 a)
    (block : ∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (src (idx y).1,(idx y).2) (src (idx y).1,(idx x).2))
    (ψ : F →+* ℂ) (b : X → (Fin d → ℕ) → ℂ)
    {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∃ M E, U.map ψ = shiftedJet S (Equiv.refl _) 1 b + M + E ∧
      M.rank ≤ r ∧ ∀ y x, ‖E y x‖ ≤ ε)
    (uJet : ∃ a, U = shiftedJet S (Equiv.refl _) 1 a) :
    ∃ M E, V.map ψ = shiftedJet S idx 1 (b ∘ src) + M + E ∧
      M.rank ≤ Fintype.card T * r ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  obtain ⟨M,E,heq,hr,he⟩ := h
  let f : Y → T × (X × ↥S) := fun y => ((split (idx y).1).1,src (idx y).1,(idx y).2)
  let lift := fun A : Matrix (X × ↥S) (X × ↥S) ℂ =>
    ((1 : Matrix T T ℂ) ⊗ₖ A).submatrix f f
  refine ⟨lift M,lift E,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := jet
    obtain ⟨c,hc⟩ := uJet
    ext y x
    have hv := congrFun (congrFun heq (src (idx y).1,(idx y).2)) (src (idx x).1,(idx x).2)
    by_cases hy : (idx y).1 = (idx x).1
    · rw [Matrix.map_apply,block y x hy]
      simpa [lift,f,Matrix.one_apply,shiftedJet,hy] using hv
    by_cases ht : (split (idx y).1).1 = (split (idx x).1).1
    · have hn : src (idx y).1 ≠ src (idx x).1 := fun h =>
        hy (split.injective (Prod.ext ht (by simpa only [hs] using h)))
      rw [hc] at hv
      rw [ha]
      simpa [lift,f,Matrix.one_apply,shiftedJet,hy,ht,hn] using hv
    · simp [ha,lift,f,Matrix.one_apply,shiftedJet,hy,ht]
  · exact (Matrix.rank_submatrix_le _ _ _).trans ((rank_kronecker_le _ _).trans
      (Nat.mul_le_mul (Matrix.rank_le_card_width _) hr))
  · intro y x
    by_cases ht : (split (idx y).1).1 = (split (idx x).1).1
    · simpa [lift,f,Matrix.one_apply,ht] using he (src (idx y).1,(idx y).2) (src (idx x).1,(idx x).2)
    · simp [lift,f,Matrix.one_apply,ht,hε]

#print axioms curveJetPullError
end
end Q484.JointCrystal
