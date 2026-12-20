import ScaledActual
import TreeInf

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem uniform_inf_unscaled_J25 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (M L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        sInf (joiningLengths25 p) * patternEntropy ρ := by
  intro Y ρ hρ
  apply joiningLengths25_inf p e x he tree
  rintro l ⟨V, inst, f, y, hy, ht⟩
  letI : Fintype V := inst
  exact uniform_from_frozen_unscaled_ATG25 p hp support A ha hs D read Z G b q hZ hG hq
    extension comparison boundary flat M l f y hy ht hM bound hρ

theorem joining_tree_approx_J25 {S : Type} (p : S → ℝ × ℝ)
    (hne : (joiningLengths25 p).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ joiningLengths25 p, sInf (joiningLengths25 p) ≤ l ∧
      l < sInf (joiningLengths25 p) + ε := by
  have hb : BddBelow (joiningLengths25 p) := by
    refine ⟨0, ?_⟩
    rintro l ⟨V, _, _, _, _, ht⟩
    exact ht.nonneg
  obtain ⟨l, hl, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf (joiningLengths25 p)) hε)
  exact ⟨l, hl, csInf_le hb hl, hlt⟩

#print axioms uniform_inf_unscaled_J25
#print axioms joining_tree_approx_J25
end Q484.Crystal.NeroFirstCopy
