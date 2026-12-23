import U30_hull
import Q484.Perimeter.Integration
import Q484.Perimeter.Insert

namespace Q484.Perimeter.Scalar
open Q484.Tensor Q484.Spectral
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)

private theorem u30_pair_eq (pair' : ∀ a b, Δ {a,b} = cartesianLength a b)
    (a b : ℝ × ℝ) : δ {a,b} - Δ {a,b} = 0 := by
  have h : cartesianLength b a = cartesianLength a b := by
    unfold cartesianLength
    congr 1
    ring
  rw [δ_pair,pair',h]
  ring

include diag pos pair
theorem u30_chain {s t : Set (ℝ × ℝ)} (chain : Expansion s t) :
    δ s - Δ s ≤ δ t - Δ t := by
  induction chain with
  | same hs ns ht nt h =>
    rw [δ_hull _ _ hs ns ht nt h, u30_hull G diag pos pair hs ht h]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | @fan s a b x hs ha hb cross =>
    by_cases hx : x ∈ s
    · rw [Set.insert_eq_of_mem hx]
    by_cases hex : ∃ c ∈ s, a ≠ c
    · obtain ⟨c,hc,hac⟩ := hex
      have aux : ∃ d ∈ s, a ≠ d ∧
          ∀ y ∈ s, ∃ z, z ∈ segment ℝ x y ∧ z ∈ segment ℝ a d := by
        by_cases h : a = b
        · subst b
          refine ⟨c,hc,hac,?_⟩
          intro y hy
          obtain ⟨z,hz,hza⟩ := cross y hy
          rw [segment_same, Set.mem_singleton_iff] at hza
          exact ⟨z,hz,hza.symm ▸ left_mem_segment ℝ a c⟩
        · exact ⟨b,hb,h,cross⟩
      obtain ⟨d,hd,had,hcross⟩ := aux
      have hax : a ≠ x := fun e => hx (e ▸ ha)
      have hdx : d ≠ x := fun e => hx (e ▸ hd)
      have hp := pos {a,d,x} (by simp) ⟨a,by simp,d,by simp,had⟩
      have tri := Digits1513.u30_triangle G diag had hax hdx hp
      rw [pair a d,pair a x,pair d x] at tri
      linarith only [tri, chord_increment hs ha hd hcross,
        u30_marginal G diag pos pair hs ha hd had hx]
    · have he : s = {a} := by
        apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr ha)
        intro y hy
        exact Set.mem_singleton_iff.mpr (by by_contra h; exact hex ⟨y,hy,Ne.symm h⟩)
      have hz : δ {a} - Δ {a} = 0 := by simpa using u30_pair_eq pair a a
      rw [he,hz,u30_pair_eq pair x a]

theorem u30_cuts {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ns : s.Nonempty)
    (ht : t.Finite) (nt : t.Nonempty) (h : convexHull ℝ s ⊆ convexHull ℝ t) :
    0 ≤ δ s - Δ s ∧ δ s - Δ s ≤ δ t - Δ t := by
  refine ⟨?_,u30_chain G diag pos pair
    (expansion_of_hull expand_insert hs ns ht nt ((subset_convexHull ℝ s).trans h))⟩
  obtain ⟨a,ha⟩ := ns
  have hz : δ {a} - Δ {a} = 0 := by simpa using u30_pair_eq pair a a
  rw [← hz]
  exact u30_chain G diag pos pair (expansion_of_hull expand_insert
    (Set.finite_singleton a) (Set.singleton_nonempty a) hs ⟨a,ha⟩
    (Set.singleton_subset_iff.mpr (subset_convexHull ℝ s ha)))

end Q484.Perimeter.Scalar
