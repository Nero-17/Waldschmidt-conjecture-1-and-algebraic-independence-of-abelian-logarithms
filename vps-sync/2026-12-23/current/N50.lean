import N50_Limit
import N50_Data

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset
open scoped Classical

private theorem n50_diameter_relabel {S T : Type} [Fintype S] [Fintype T]
    (e : S ≃ T) (p : S → ℝ × ℝ) : siteDiameter (p ∘ e.symm) = siteDiameter p := by
  unfold siteDiameter
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨(e.symm i,e.symm j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨(e i,e j),by simp⟩

/- Uniform network bound on the original finite placement, allowing
the spanning tree to use auxiliary vertices. -/
set_option maxHeartbeats 1800000 in
theorem n50 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support A D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (j : S ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p D (fun i => (Z i : ℂ)) M) :
    let Y := originalIndicator support A D read
    let ε := frob E / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ a, (log (Fintype.card (A a)) / log 2) * Q484.Tensor.δ (p '' support a)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  intro Y ε ρ hρ
  obtain ⟨_,_,_,hcard,herr,_,hn⟩ :=
    n50_original_data support A ha D read Z G E split b q hq
  change 0 ≤ ρ at hn
  rcases subsingleton_or_nontrivial S with h | h
  · letI : IsEmpty J := ⟨fun a => by
      obtain ⟨v,_,w,_,hne⟩ := hs a
      exact hne (h.elim v w)⟩
    have hcost : 0 ≤ siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
      rcases isEmpty_or_nonempty S with hempty | hne
      · simp
      let i := Classical.choice hne
      have hc : (1 : ℝ) ≤ Fintype.card (∀ i, D i) := by
        exact_mod_cast (show 1 ≤ Fintype.card (∀ i, D i) from hcard)
      exact mul_nonneg ((sqrt_nonneg _).trans (length_le_siteDiameter p i i))
        (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num)))
    rw [Finset.sum_of_isEmpty]
    exact add_nonneg (add_nonneg hM (mul_nonneg hn hcost))
      (mul_nonneg tree.nonneg (patternEntropy_nonneg ⟨hn, hρ.trans (by norm_num)⟩))
  let e := Fintype.equivFin S
  letI : Nontrivial (Fin (Fintype.card S)) := e.injective.nontrivial
  have back : (p ∘ e.symm) ∘ e = p := by funext i; simp
  have price : geodesicLogBound ((p ∘ e.symm) ∘ e) D (fun i => (Z i : ℂ)) M := by
    rw [back]
    exact hz
  have lim := n50_limit extension comparison boundary e support A ha
    (fun a => (hs a).nonempty) D read Z G b q hq hZ hG (p ∘ e.symm)
    (hp.comp e.symm.injective) (e.symm.toEmbedding.trans j) x
    (fun i => hj (e.symm i)) tree hM price
  try dsimp only at lim
  rw [back, n50_diameter_relabel e p, ← herr] at lim
  exact lim hρ

#print axioms n50
end Q484.Spectral
