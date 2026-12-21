import JATGAppDefinition

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral
open scoped Classical
noncomputable section

def emptyPrice1509 {X : Type} (price : Set X → ℝ) (V : Set X) : ℝ :=
  if V.Nonempty then price V else 0

theorem emptyPriceImage1509 {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) : emptyPrice1509 price (f '' V) = δ V := by
  rcases V.eq_empty_or_nonempty with h | h
  · subst V
    simp [emptyPrice1509, δ, width]
  · rw [emptyPrice1509, if_pos (h.image f), hper V hv h]

theorem Raw.diameter1509 {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (R : Raw 𝕜 Δ)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (i j : S) : cartesianLength (p i) (p j) ≤ Δ (Set.range p) := by
  have h := R.restrict p hp {i,j} Set.univ (Set.insert_nonempty _ _) (Set.subset_univ _)
  rwa [Set.image_univ, Set.image_insert_eq, Set.image_singleton, pair] at h

theorem hullWidth1509 (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty) :
    width (convexHull ℝ V) = width V := by
  funext θ
  have hi : convexHull ℝ V ⊆ {p | proj θ p ∈ Set.Icc (sInf (proj θ '' V)) (sSup (proj θ '' V))} := by
    apply convexHull_min
    · intro p hp
      exact ⟨csInf_le (hv.image _).bddBelow (Set.mem_image_of_mem _ hp),
        le_csSup (hv.image _).bddAbove (Set.mem_image_of_mem _ hp)⟩
    · intro p hp q hq a b ha hb hab
      have he : proj θ (a • p + b • q) = a • proj θ p + b • proj θ q := by
        simp [proj, smul_eq_mul] <;> ring
      change proj θ (a • p + b • q) ∈ Set.Icc _ _
      rw [he]
      exact convex_Icc _ _ hp hq ha hb hab
  have hu : BddAbove (proj θ '' convexHull ℝ V) := by
    refine ⟨sSup (proj θ '' V), ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (hi hp).2
  have hl : BddBelow (proj θ '' convexHull ℝ V) := by
    refine ⟨sInf (proj θ '' V), ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (hi hp).1
  refine le_antisymm (width_hull_le _ V (hn.mono (subset_convexHull ℝ V)) hv
    (Set.Subset.refl _) θ) ?_
  unfold width
  exact sub_le_sub (csSup_le_csSup hu (hn.image _) (Set.image_mono (subset_convexHull ℝ V)))
    (csInf_le_csInf hl (hn.image _) (Set.image_mono (subset_convexHull ℝ V)))

theorem priceConvexHullIntegral1509 {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty) :
    2 * price (f '' V) = ∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ := by
  rw [hper V hv hn, hullWidth1509 V hv hn, δ]
  ring

end
end Q484.Perimeter
