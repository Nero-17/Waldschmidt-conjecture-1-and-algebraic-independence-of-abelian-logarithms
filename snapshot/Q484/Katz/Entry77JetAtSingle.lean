import Q484.HeightFull.JetAtPoint
namespace Q484.Katz
open Q484.HeightFull MvPolynomial
variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {n : ℕ} (denom : T → P) (W : Fin n → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K)

theorem entry77JetAtSingle (point : T → P → F) (u : U) (k : Fin n → ℕ) :
    jetAtPoint denom W q point u k = jetAtPoint denom W (fun _ : Unit => q u) point () k := by
  rfl

theorem entry77JetIndexDegree (k : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm k).degree = ∑ i, k i := by
  rw [Finsupp.degree_apply]
  change (Finsupp.equivFunOnFinite.symm k).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp)] <;> rfl

#print axioms entry77JetAtSingle
#print axioms entry77JetIndexDegree
end Q484.Katz
