import JPack1431AppPerimeter
import Q484.Perimeter.Raw
import Q484.Perimeter.FlatLaw

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

theorem forcedPair1431 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) (a b : ℝ × ℝ) :
    δ {a,b} = cartesianLength a b := by
  let F := canonicalFlat cost h
  have pair := flatPair F h
  have hp := perimeter_from_diagonals
    (unpricedPlane F (selectorPrice_empty cost))
    (unpricedDiagonals F (selectorPrice_empty cost))
    (flatPositive F pair) pair
  exact (hp {a, b} ((Set.finite_singleton b).insert a) ⟨a, by simp⟩).symm.trans (pair a b)

end Q484.Perimeter

namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
open Q484.Tensor (δ)
open scoped Classical

theorem rawSupportedSum1431 {Δ : Set (ℝ × ℝ) → ℝ}
    (R : Q484.Perimeter.Raw ℚ Δ) (G : WholePlane ℚ Δ) (rep : R.represents G)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p)
    {J : Type} [Fintype J] (I : J → Set S) (hi : ∀ j, (I j).Nonempty)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    ∃ ap : 0 < Δ (Set.range p),
    Δ (Set.range p) * (∑ j, Real.log ((G.atSites S p hp ap).value
      (fun i => i ∈ I j → D j) (fullDiagonal (I j) (D j))) / Real.log 2) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne S
  have ap := R.positive pair (Set.range p) (Set.finite_range p)
    ⟨p a, ⟨a,rfl⟩, p b, ⟨b,rfl⟩, hp.ne hab⟩
  exact ⟨ap, sum_supported_alphabets1431 G (R.bits G rep) (R.positive pair)
    pair S p hp ap I hi D⟩

open Q484.Spectral Q484.Tensor in
theorem sharedPriceSum1431 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary)
    (R : Q484.Perimeter.Raw ℚ δ) (G : WholePlane ℚ δ) (rep : R.represents G)
    (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p)
    {J : Type} [Fintype J] (I : J → Set S) (hi : ∀ j, (I j).Nonempty)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    ∃ ap : 0 < δ (Set.range p),
      δ (Set.range p) * (∑ j, Real.log ((G.atSites S p hp ap).value
        (fun i => i ∈ I j → D j) (fullDiagonal (I j) (D j))) / Real.log 2) =
        ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) :=
  rawSupportedSum1431 R G rep (forcedPair1431 cost h) S p hp I hi D

end Q484.Perimeter.Scalar
