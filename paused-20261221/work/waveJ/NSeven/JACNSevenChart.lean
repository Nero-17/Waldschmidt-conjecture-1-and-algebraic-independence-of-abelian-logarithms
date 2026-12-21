import JXNSevenChart
import JABNSevenPaper

namespace Q484.Curve
open Module Q484.Rank

def n7_chart_rank_chain {F S L : Type} [Field F] [CommRing S] [IsDomain S]
    [Field L] [Algebra F S] [Algebra F L] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : S →ₐ[F] L) (φ : FractionRing S →+* L) (M : Matrix ι κ (FractionRing S))
    (r : ℕ) : Prop :=
  r = M.rank ∧ M.rank = (M.map φ).rank ∧
    ∀ (a b : ι → S) (c d : κ → S), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      (∀ j, c j ≠ 0) → (∀ j, d j ≠ 0) →
      (M.map φ).rank = (Matrix.of fun i j => (x (a i) / x (b i)) *
        ((x (c j) / x (d j)) * φ (M i j))).rank

set_option maxHeartbeats 1200000 in
theorem n7_chart_stacked_local_rank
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
    n7_chart_rank_chain x (n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction h)) A
      (finrank (FractionRing S) (Submodule.span (FractionRing S) (Set.range (fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)))))) := by
  classical
  intro A
  let φ := n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction h)
  have he := n7_rank_map_field φ A
  refine ⟨(n7_stacked_specialized_rank u hu h D hd φ pull n d c σ a T J j).2.trans he,
    he.symm, ?_⟩
  intro l m v w hl hm hv hw
  exact he.trans (n7_hit_stacked_fraction_rank x t ht h l m v w hl hm hv hw A).symm

end Q484.Curve
