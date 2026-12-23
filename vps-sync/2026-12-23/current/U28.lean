import U28_contract
import U28_scale
import U28_copy

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem u28_network (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J I U O : Type} [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [Fintype U] [Fintype O]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M c : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M) (hc : 0 < c)
    (R : J → Type) [∀ j, Fintype (R j)] (site : ∀ j, R j → S)
    (D : ∀ j, R j → Type) [∀ j i, Fintype (D j i)]
    (V : I → ∀ j, (∀ i, D j i) → ℂ)
    (o : O → S) (E : O → Type) [∀ i, Fintype (E i)] (W : (∀ i, E i) → ℂ)
    (A : I → ∀ i, Matrix (incidenceBasis o E i) (∀ j, incidenceBasis (site j) (D j) i) ℂ)
    (out : (∑ k, contractSites (A k)
      (siteProduct (fun j => incidenceTensor (site j) (D j) (V k j)))) = incidenceTensor o E W)
    (B : I → J → ℝ) (hb : ∀ k j, 0 ≤ B k j) (budget : ∀ k, (∑ j, B k j) ≤ M)
    (bound : ∀ k j, geodesicLogBound (p ∘ site j) (D j) (V k j) (B k j)) :
    let N := M + L * (log (Fintype.card I) / log 2)
    geodesicLogBound (fun i => c • p (o i)) E W (c*N) ∧
    ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : O → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (c • p (o i)) (c • p (o j))) →
      ∃ f : ℝ × ℝ → T.Y, f ∘ (fun i => c • p (o i)) = q ∧
        (∀ a b, T.dist (f a) (f b) ≤ cartesianLength a b) ∧
        T.cost O (f ∘ (fun i => c • p (o i))) E W ≤ c*N := by
  intro N
  have hn : 0 ≤ log (Fintype.card I) := by
    rcases isEmpty_or_nonempty I with h|h
    · simp
    · exact log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  have hN : 0 ≤ N := add_nonneg hM
    (mul_nonneg tree.nonneg (div_nonneg hn (log_nonneg (by norm_num))))
  have net := geodesicNetworkLog extension comparison p e x he tree hM R site D V
    (incidenceBasis o E) A B hb budget bound
  rw [out] at net
  have erased := (eraseAuxiliary1631 extension comparison p o E W hN).mp net
  have scaled := geodesicLogBound.scaleActual extension comparison hN hc erased
  refine ⟨scaled, ?_⟩
  intro T ht g q hq
  obtain ⟨f,hf,hs⟩ := u28_extend_geodesic comparison ht g (fun i => c • p (o i)) q hq
  refine ⟨f,hf,hs,?_⟩
  rw [hf]
  exact (geodesicLogBound_iff _ _ _ (mul_nonneg hc.le hN)).mp scaled T ht g q hq

theorem u28_contract_scaled (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J U R : Type} [Fintype S] [Fintype J] [DecidableEq J] [Fintype U] [Fintype R]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L : ℝ} (tree : TreeSpan x Set.univ L)
    (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : ∀ j, (∀ i, D j i) → ℂ)
    (site : R → S) (E : R → Type) [∀ i, Fintype (E i)]
    (W : (∀ i, E i) → ℂ)
    (A : ∀ i, Matrix (incidenceBasis site E i) (∀ j, D j i) ℂ)
    (out : contractSites A (siteProduct V) = incidenceTensor site E W)
    (B : J → ℝ) (hb : ∀ j, 0 ≤ B j)
    {c : ℝ} (hc : 0 < c)
    (bound : ∀ j, geodesicLogBound p (D j) (V j) (B j)) :
    geodesicLogBound (fun i => c • p (site i)) E W (c * ∑ j, B j) := by
  have hm : 0 ≤ ∑ j, B j := Finset.sum_nonneg (fun j _ => hb j)
  exact geodesicLogBound.scaleActual extension comparison hm hc
    (u28_contract extension comparison p e x he tree D V site E W A out B hb bound)

end Q484.Unnumbered20
