import JACNSevenChart

namespace Q484.Curve
open Module Q484.Rank

def n7_chart_local_entries {F S L : Type} [Field F] [CommRing S] [IsDomain S]
    [Field L] [Algebra F S] [Algebra F L] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : S →ₐ[F] L) (φ : FractionRing S →+* L) (M : Matrix ι κ (FractionRing S))
    (r : ℕ) : Prop :=
  ∀ (a b : ι → S) (c d : κ → S), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    (∀ j, c j ≠ 0) → (∀ j, d j ≠ 0) →
    ∀ B : Matrix ι κ L,
      (∀ i j, (x (b i) * x (d j)) * B i j =
        (x (a i) * x (c j)) * φ (M i j)) → B.rank = r

set_option maxHeartbeats 1200000 in
theorem n7_chart_specialized_entry_rank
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
    n7_chart_local_entries x (n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction h)) A
      (finrank (FractionRing S) (Submodule.span (FractionRing S) (Set.range (fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)))))) := by
  classical
  intro A
  let φ := n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction h)
  obtain ⟨hr,he,hscale⟩ := n7_chart_stacked_local_rank x t ht h u hu D hd pull n d c σ a T J j
  intro l m v w hl hm hv hw B hB
  have hx := n7_hit_trdeg_injective x t ht (n7_chart_trdeg_of_fraction h)
  have e : B = Matrix.of fun i k => (x (l i) / x (m i)) *
      ((x (v k) / x (w k)) * φ (A i k)) := by
    ext i k
    have hm' : x (m i) ≠ 0 := fun e => hm i (hx (e.trans (map_zero x).symm))
    have hw' : x (w k) ≠ 0 := fun e => hw k (hx (e.trans (map_zero x).symm))
    apply mul_left_cancel₀ (mul_ne_zero hm' hw')
    rw [hB i k, Matrix.of_apply]
    field_simp
    <;> ring
  rw [e]
  exact (hscale l m v w hl hm hv hw).symm.trans (he.symm.trans hr.symm)

end Q484.Curve
