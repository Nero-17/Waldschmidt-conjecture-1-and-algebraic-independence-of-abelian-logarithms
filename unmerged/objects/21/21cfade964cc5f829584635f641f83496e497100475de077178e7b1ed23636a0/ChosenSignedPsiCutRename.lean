import Q484.JointCrystal.ManyArithmeticFinalSlot

namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal MvPolynomial

variable {I J S F Z T A X : Type} [Field F] [Fintype X]

theorem signed_psi_cut_rename (cut : ℕ) (terms : Z → ℕ → Finset T)
    (q : Z → ℕ → T → MvPolynomial A F)
    (P : Z → ℕ → T → (A →₀ ℕ) → Matrix X X (MvPolynomial (FinalParam I J S) F))
    (B₁ : (A →₀ ℕ) → Matrix X X F) (right : Matrix X X F) (lift : Z → Matrix X X F) :
    let Q := fun u h t m => P u h t m * (B₁ m).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    let total := fun u => ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support, Q u h t m
    let ops := fun u => (total u * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J S) F)).map (rename signedSlot)
    let pol := fun u h t m => Matrix.of fun i j => rename signedSlot (P u h t m i j)
    ops = fun u => (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support,
      pol u h t m * (B₁ m).map (C : F →+* MvPolynomial (SignedSlot I J S) F)) *
        right.map (C : F →+* MvPolynomial (SignedSlot I J S) F) +
      (lift u).map (C : F →+* MvPolynomial (SignedSlot I J S) F) := by
  intro Q total ops pol
  funext u
  ext i j : 1
  simp only [ops,total,Q,pol,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,
    Matrix.sum_apply,Matrix.of_apply,map_add,map_sum,map_mul,rename_C]

#print axioms signed_psi_cut_rename
end Q484.JointCrystal
