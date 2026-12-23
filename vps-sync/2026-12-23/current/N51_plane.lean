import U30
namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem n51_plane {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)) :
    Function.Injective f ∧
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      (f '' V).Finite ∧ (f '' V).Nonempty ∧ price (f '' V) = δ V) ∧
    (∀ W : Set X, W.Finite → W.Nonempty → W ⊆ Set.range f →
      (f ⁻¹' W).Finite ∧ (f ⁻¹' W).Nonempty ∧ price W = δ (f ⁻¹' W)) ∧
    ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℝ × ℝ), Function.Injective p →
      cost S (f ∘ p) (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = δ (Set.range p) := by
  have inj : Function.Injective f := by
    intro a b hab
    have hz : cartesianLength a b = 0 := by rw [← iso, hab, dist_self]
    unfold cartesianLength at hz
    have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (a.1-b.1)) (sq_nonneg (a.2-b.2)))
    rw [hz] at hs
    apply Prod.ext <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]
  have law := (u30_all_supports f iso price cost full insertTrivial wire collapse systems).1
  refine ⟨inj, fun V hv nv => ⟨hv.image f, nv.image f, law V hv nv⟩, ?_, ?_⟩
  · intro W hw nw hsub
    have hf : (f ⁻¹' W).Finite := hw.preimage inj.injOn
    have hn : (f ⁻¹' W).Nonempty := by
      obtain ⟨w,hw'⟩ := nw
      obtain ⟨a,rfl⟩ := hsub hw'
      exact ⟨a,hw'⟩
    refine ⟨hf,hn,?_⟩
    have eq := law _ hf hn
    rwa [Set.image_preimage_eq_of_subset hsub] at eq
  · intro S _ _ p hp
    rw [full S _ (inj.comp hp), Set.range_comp]
    exact law _ (Set.finite_range p) (Set.range_nonempty p)

end
end Q484.Perimeter
