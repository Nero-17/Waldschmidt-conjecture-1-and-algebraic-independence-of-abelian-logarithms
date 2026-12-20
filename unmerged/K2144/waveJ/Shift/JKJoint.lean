import CommonRegulatorsFromJoint

namespace Q484.Signed

/-- Restrict the marked grid to the common multiple and the two distinguished
Frobenius entries. The injectivity check uses disjoint grid blocks. -/
theorem common_joint_of_grid {K L ι σ τ : Type*}
    [Field K] [Field L] [Algebra K L]
    (grid : (σ × ι) ⊕ Sym2 ι ⊕ τ → L)
    (indep : AlgebraicIndependent K grid)
    {first second : σ} (separate : first ≠ second)
    {left right : τ} (different : left ≠ right)
    (q : ι → L) (a : K)
    (mark : ∀ k, grid (.inl (first,k)) = algebraMap K L a * q k) :
    AlgebraicIndependent K (Sum.elim
      (Sum.elim (Sum.elim (fun k => algebraMap K L a * q k)
        (fun k => grid (.inl (second,k)))) (fun z => grid (.inr (.inl z))))
      (fun r : Bool => if r then grid (.inr (.inr right)) else grid (.inr (.inr left)))) := by
  let pick : ((ι ⊕ ι) ⊕ Sym2 ι) ⊕ Bool → (σ × ι) ⊕ Sym2 ι ⊕ τ :=
    Sum.elim (Sum.elim (Sum.elim (fun k => .inl (first,k))
      (fun k => .inl (second,k))) (fun z => .inr (.inl z)))
      (fun r => .inr (.inr (if r then right else left)))
  have inj : Function.Injective pick := by
    rintro (((i|i)|i)|b) (((j|j)|j)|c) <;>
      (try cases b) <;> (try cases c) <;>
      simp [pick, separate, Ne.symm separate, different, Ne.symm different]
  have h := indep.comp pick inj
  convert h using 1
  funext k
  rcases k with (((i|i)|i)|b)
  · exact (mark i).symm
  · rfl
  · rfl
  · cases b <;> rfl

end Q484.Signed
