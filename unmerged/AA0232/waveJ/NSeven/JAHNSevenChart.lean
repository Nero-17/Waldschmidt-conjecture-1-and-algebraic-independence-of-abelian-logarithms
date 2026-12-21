import JACNSevenChart

namespace Q484.Curve
open Module Q484.Rank

theorem n7_chart_row_basis_rank {L : Type} [Field L]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ L)
    (e : (κ → L) ≃ₗ[L] (κ → L)) :
    (Matrix.of fun i j => e (A i) j).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change finrank L (Submodule.span L (Set.range (e.toLinearMap ∘ A.row))) = _
  rw [Set.range_comp, ← Submodule.map_span]
  exact e.finrank_map_eq _

def n7_chart_basis_rank {K L : Type} [Field K] [Field L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : K →+* L) (A : Matrix ι κ K) (r : ℕ) : Prop :=
  ∀ e : (κ → L) ≃ₗ[L] (κ → L), (Matrix.of fun i j => e ((A.map φ) i) j).rank = r

set_option maxHeartbeats 1200000 in
theorem n7_chart_local_basis_rank
    {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
    [Algebra F S] [Algebra F L] [CharZero (FractionRing S)]
    {V I : Type*} [AddCommGroup V] [Module F V] [Fintype I]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F (FractionRing S) ≤ 1)
    (u : FractionRing S) (hu : Transcendental F u)
    (D : Derivation F (FractionRing S) (FractionRing S)) (hd : D u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual (FractionRing S)
      (Derivation F (FractionRing S) (FractionRing S)))
    (n d c : I → ℕ) [∀ i, NeZero (n i)]
    (σ : I → Type*) [∀ i, Fintype (σ i)]
    (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F)) (j : Σ i, σ i) :
    let A := Matrix.of fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D
    n7_chart_basis_rank (n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction h)) A
      (finrank (FractionRing S) (Submodule.span (FractionRing S) (Set.range (fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)))))) := by
  classical
  intro A
  obtain ⟨hr,he,_⟩ := n7_chart_stacked_local_rank x t ht h u hu D hd pull n d c σ a T J j
  intro e
  exact (n7_chart_row_basis_rank (A.map (n7_hit_fraction x t ht
    (n7_chart_trdeg_of_fraction h))) e).trans (hr.trans he).symm

end Q484.Curve
