import Q484.HeightComplex.PrincipalFW
namespace Q484.Height.FW
open Filter Topology
open scoped Classical
noncomputable section
def partialLaurent (P : Periods) (S : Finset ℂ) (c : Index → ℂ) (z : ℂ) (M : ℕ) :=
  ∑ i ∈ terms S M, normalized c i *
    ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[order i]) (seed P i) z

def poleTerm (P : Periods) (u : ℂ) (j : ℕ) (z : ℂ) :=
  normalized (fun _ => 1) (some (u,j)) *
    ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[order (some (u,j))]) (seed P (some (u,j))) z

def LaurentExpansion (P : Periods) (S : Finset ℂ) : Prop :=
  ∀ (L : ℂ → ℂ) (r B : ℝ), Hyp P S L r B → 1 ≤ B →
    ∃ c : Index → ℂ,
      (∀ u ∈ S, ∀ j : ℕ, ‖c (some (u,j))‖ ≤ B * r^(j+1)) ∧
      ∀ z, away P S (4*r) z →
        Tendsto (partialLaurent P S c z) atTop (𝓝 (L z))

def LaurentCauchy (P : Periods) (S : Finset ℂ) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∃ z, away P S (4*r) z ∧ ∀ u ∈ S.erase 0, ‖poleTerm P u 0 z‖ ≤ C) ∧
      ∀ z, away P S (4*r) z → ∀ u ∈ S, ∀ j : ℕ, 1 ≤ j →
        ‖poleTerm P u j z‖ ≤ C / (2*r)^(j+1)
end
end Q484.Height.FW
