import Q484.Katz.Entry77LetterTruncated
namespace Q484.Katz
open MvPolynomial Q484.Quant Q484.Tensor
noncomputable section

def entry77Expand {R W T : Type} [CommRing R] (s : Finset T) (c : T → R)
    (words : T → List W) (x : W → R) : R :=
  ∑ t ∈ s, c t * ((words t).map x).prod

theorem entry77Expand_map {R W T K : Type} [CommRing R] [NormedField K]
    (φ : R →+* K) (s : Finset T) (c : T → R) (words : T → List W) (x : W → R) :
    φ (entry77Expand s c words x) = jetLetter s (φ ∘ c) words (φ ∘ x) := by
  simp only [entry77Expand, jetLetter, map_sum, map_mul, map_list_prod, List.map_map, Function.comp_apply]

theorem entry77RowCut {F K V W T : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (pt : V → K) (s : Finset T) (c : T → F) (words : T → List W)
    (a : W → F) (poly : W → MvPolynomial V F)
    (pureJet recvJet : W → K) (height P δ : ℝ)
    (hd : 0 ≤ δ) (price : (2:ℝ)^height * δ ≤ (2:ℝ)^(-40*P))
    (hc : ∀ t ∈ s, ‖σ (c t)‖ ≤ (2:ℝ)^height)
    (ha : ∀ w, σ (a w) = pureJet w)
    (cut : ∀ w, localPair 1 δ (recvJet w) (eval pt (MvPolynomial.map σ (poly w))))
    (receive : recvJet = pureJet) :
    localPair ((2:ℝ)^height) ((2:ℝ)^(-40*P)) (σ (entry77Expand s c words a))
      (eval pt (MvPolynomial.map σ (entry77Expand s (C ∘ c) words poly))) := by
  let φ := (eval pt).comp (MvPolynomial.map σ)
  have h : ∀ w, localPair 1 δ ((σ ∘ a) w) ((φ ∘ poly) w) := by
    intro w
    rw [Function.comp_apply, ha, ← receive]
    exact cut w
  have eq : φ ∘ C ∘ c = σ ∘ c := by
    funext t
    simp [φ]
  change localPair _ _ _ (φ _)
  rw [entry77Expand_map, entry77Expand_map, eq]
  have pair := jetLetterPair (H := (2:ℝ)^height) hd (by positivity) h s (σ ∘ c) words hc
  exact ⟨pair.1,pair.2.1,pair.2.2.trans price⟩

#print axioms entry77RowCut
end
end Q484.Katz

