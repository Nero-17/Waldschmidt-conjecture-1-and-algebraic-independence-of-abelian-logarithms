import JADNSevenPaper

namespace Q484.Curve
open Module Q484.Rank

set_option maxHeartbeats 2400000 in
theorem n7_stacked_normal_dimensions
    {F K L : Type} [Field L] [Field F] [Field K] [Algebra F K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module F V] [Fintype I]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c : I → ℕ) [∀ i, NeZero (n i)]
    (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F)) (i : I) :
    (∀ s : σ i, let j : Σ k, σ k := ⟨i,s⟩
      let A := (Matrix.of fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D).map φ
      ∀ P : Submodule L (Fin (a j) → L),
        Submodule.span L (Set.range A) ≤ P →
        finrank L ((Submodule.span L (Set.range A)) →ₗ[L] ((Fin (a j) → L) ⧸ P)) =
          finrank K (Submodule.span K (Set.range (fun r p => pull
            ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) *
          (a j - finrank L P)) ∧
    (∀ s : τ i, let j : Σ k, τ k := ⟨i,s⟩
      let A := (Matrix.of fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r)) D).map φ
      ∀ P : Submodule L (Fin (b j) → L),
        Submodule.span L (Set.range A) ≤ P →
        finrank L ((Submodule.span L (Set.range A)) →ₗ[L] ((Fin (b j) → L) ⧸ P)) =
          finrank K (Submodule.span K (Set.range (fun r p => pull
            ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) *
          (b j - finrank L P)) := by
  classical
  obtain ⟨hs, htau⟩ := n7_both_splits_specialized_rank t ht h D hd φ pull n d c σ τ a b T U J i
  constructor
  · intro s j A P _
    have hr := hs s
    change _ = A.rank at hr
    rw [hr, n7_stacked_rank_as_rows A, Module.finrank_linearMap]
    have hq := Submodule.finrank_quotient_add_finrank P
    rw [Module.finrank_pi, Fintype.card_fin] at hq
    have eq : finrank L ((Fin (a j) → L) ⧸ P) = a j - finrank L P := by omega
    rw [eq]
  · intro s j A P _
    have hr := htau s
    change _ = A.rank at hr
    rw [hr, n7_stacked_rank_as_rows A, Module.finrank_linearMap]
    have hq := Submodule.finrank_quotient_add_finrank P
    rw [Module.finrank_pi, Fintype.card_fin] at hq
    have eq : finrank L ((Fin (b j) → L) ⧸ P) = b j - finrank L P := by omega
    rw [eq]

end Q484.Curve
