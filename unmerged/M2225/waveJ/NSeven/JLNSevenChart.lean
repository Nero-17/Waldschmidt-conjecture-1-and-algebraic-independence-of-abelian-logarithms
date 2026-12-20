import JKChart

namespace Q484.Curve

theorem n7_chart_join_row {F K : Type*} [Field F] [Field K] [Algebra F K]
    {I : Type*} (n d : I → ℕ) (σ τ : I → Type*)
    [∀ i, Fintype (σ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (j : Σ i, τ i) (r : Fin (b j)) (v : Fin (n j.1)) (k : Fin (d j.1)) :
    letI := Classical.decEq (Σ s : σ j.1, Fin (n j.1) × Fin (a ⟨j.1,s⟩))
    algebraMap F K ((Matrix.of fun w l => U j.1 (Pi.single l 1) ⟨j.2,w,r⟩) v k) =
      ∑ z : (Σ s : σ j.1, Fin (n j.1) × Fin (a ⟨j.1,s⟩)),
        algebraMap F K (U j.1 ((T j.1).symm (Pi.single z 1)) ⟨j.2,v,r⟩) *
        algebraMap F K ((Matrix.of fun w l => T j.1 (Pi.single l 1) ⟨z.1,w,z.2.2⟩) z.2.1 k) := by
  letI := Classical.decEq (Σ s : σ j.1, Fin (n j.1) × Fin (a ⟨j.1,s⟩))
  refine (n7_chart_scalar_matrix (K := K) (T j.1) (U j.1)
    (Pi.single k 1) ⟨j.2,v,r⟩).trans ?_
  apply Finset.sum_congr rfl
  intro z _
  cases z with
  | mk s p =>
    cases p
    exact mul_comm _ _

end Q484.Curve
