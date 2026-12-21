import JScaleTargetLog
import JGeodesicSum1625
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

def geodesicLogBound {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) : Prop :=
  ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
    (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      ordinaryLogCost T q D V ≤ (M : WithBot ℝ)

theorem geodesicLogBound_iff {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    geodesicLogBound p D V M ↔ geodesicCostBound p D V M := by
  constructor
  · intro h T ht geo q hq
    exact (scaleTargetLogBound ht.1 q D V hM).mp (h T ht geo q hq)
  · intro h T ht geo q hq
    exact (scaleTargetLogBound ht.1 q D V hM).mpr (h T ht geo q hq)

theorem geodesicPlacedCost {S R : Type} [Fintype S] [Fintype R]
    (p : S → ℝ × ℝ) (site : R → S)
    (D : R → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M : ℝ} (h : geodesicCostBound (p ∘ site) D V M) :
    geodesicCostBound p (incidenceBasis site D) (incidenceTensor site D V) M := by
  intro T ht geo q hq
  obtain ⟨m,c,ne,metric⟩ := ht.2
  letI : Nonempty T.Y := ne
  rw [ordinaryInsertion T ht.1 q site D V]
  exact h T ht geo (q ∘ site) (fun i j => hq (site i) (site j))

theorem geodesicLogBound.scaleActual (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] {p : S → ℝ × ℝ} {D : S → Type} [∀ i, Fintype (D i)]
    {V : (∀ i, D i) → ℂ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (h : geodesicLogBound p D V M) :
    geodesicLogBound (fun i => c • p i) D V (c*M) :=
  (geodesicLogBound_iff _ _ _ (mul_nonneg hc.le hM)).mpr
    (geodesicCostBound.scale extension comparison hc ((geodesicLogBound_iff p D V hM).mp h))

theorem geodesicNetworkLog (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J I U : Type} [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [Fintype U]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (R : J → Type) [∀ j, Fintype (R j)] (site : ∀ j, R j → S)
    (D : ∀ j, R j → Type) [∀ j i, Fintype (D j i)]
    (V : I → ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : I → ∀ i, Matrix (E i) (∀ j, incidenceBasis (site j) (D j) i) ℂ)
    (B : I → J → ℝ) (hb : ∀ k j, 0 ≤ B k j) (budget : ∀ k, (∑ j, B k j) ≤ M)
    (bound : ∀ k j, geodesicLogBound (p ∘ site j) (D j) (V k j) (B k j)) :
    geodesicLogBound p E (∑ k, contractSites (A k)
      (siteProduct (fun j => incidenceTensor (site j) (D j) (V k j))))
      (M + L * (log (Fintype.card I) / log 2)) := by
  have hn : 0 ≤ log (Fintype.card I) := by
    rcases isEmpty_or_nonempty I with h|h
    · simp
    · exact log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  apply (geodesicLogBound_iff _ _ _ (add_nonneg hM
    (mul_nonneg tree.nonneg (div_nonneg hn (log_nonneg (by norm_num)))))).mpr
  refine geodesicContractedSum1625 extension comparison p e x he tree hM
    (fun j => incidenceBasis (site j) (D j))
    (fun k j => incidenceTensor (site j) (D j) (V k j)) E A B hb budget ?_
  intro k j
  exact geodesicPlacedCost p (site j) (D j) (V k j)
    ((geodesicLogBound_iff _ _ _ (hb k j)).mp (bound k j))
end Q484.Unnumbered20
