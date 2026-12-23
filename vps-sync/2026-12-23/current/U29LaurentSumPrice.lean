import U29LaurentNodePrice
import Q484.Unnumbered20.NormalOverhead
import Q484.Unnumbered20.SharedSaving
import Q484.Upper.EdgeNonneg
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem u29SumTreePrice {S J : Type} [Fintype S] [Nontrivial S] [Fintype J]
    (D : S → Type) [∀ i, Fintype (D i)]
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f)
    {p : S → ℝ × ℝ} {L a base : ℝ} (tree : Q484.Perimeter.TreeSpan p Set.univ L)
    (G : OrdinarySystem S) (normal : ProbeNormal f.cost p G a) (ha : 0 < a)
    (hb : 0 ≤ base) (V : J → (∀ i, D i) → ℂ)
    (price : ∀ j, G.value D (V j) ≤ exp (base * log 2 / a)) :
    a * (log (G.value D (∑ j, V j)) / log 2) ≤
      base + L * (log (Fintype.card J) / log 2) := by
  have bound := spectral_sum_le V (G.value D) (G.value (fun i => J × D i))
    (G.mono D _) (G.add D J)
  rcases isEmpty_or_nonempty J with empty | inhabited
  · have hz : G.value D (∑ j, V j) = 0 :=
      le_antisymm (by simpa only [Fintype.sum_empty] using bound) (G.nonneg D _)
    rw [hz, Fintype.card_eq_zero, Nat.cast_zero, log_zero, zero_div,
      mul_zero, mul_zero, add_zero]
    exact hb
  have ho := normal_round_overhead p targets ord ext terminal tree J le_rfl f hf normal
  rcases (G.nonneg D (∑ j, V j)).eq_or_lt with hz | hv
  · rw [← hz, log_zero, zero_div, mul_zero]
    have hcard : (1 : ℝ) ≤ Fintype.card J := by
      exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
    exact add_nonneg hb (mul_nonneg (ha.le.trans ho.1)
      (div_nonneg (log_nonneg hcard) (log_nonneg (by norm_num))))
  exact (log_sum_cost a base _ (fun j => G.value D (V j)) ha hv bound price).trans
    (add_le_add le_rfl ho.2)

theorem u29_laurent_sum_price {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] {A s d U : ℕ} (t : ℕ)
    (packed : PackedWidths A (Fintype.card I) (Fintype.card H) s d U)
    (hs : 0 < s) (hu : 40 ≤ (U:ℝ)) (hsU : (s:ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f)
    (G : OrdinarySystem (ChainSites s)) (a : ℝ)
    (normal : ProbeNormal f.cost (chainPosition s U) G a) (ha : 0 < a)
    {L : ℝ} (tree : Q484.Perimeter.TreeSpan (chainPosition s U) Set.univ L) :
    let width := ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊
    ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ c ≤ (U:ℝ) ∧ 0 ≤ c ∧ 0 ≤ h ∧
      c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*h ∧
      (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) ∧
      (width : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ)^500)⁻¹ ∧
      let base := (t:ℝ) * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val
      let γ := (Real.sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
      let original := ∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
        δ (chainPosition s U '' edgeSupport j)
      ∀ (ρ : ℕ), ρ ≤ width → ∀ (T : Type) [Fintype T],
      ∀ (blocks : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P : T → Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
        (Q : T → Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
        (q : T → GaussianInt[X])
        (L₀ : T → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
        (R : T → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
        (b : ℕ),
        let N := t*(b+s*(b+b)+b)+b
        let M := fun v => u29M (blocks v) (P v) (Q v)
        let left := fun v => (L₀ v).submatrix id (u29Swap I H A)
        let right := fun v => (R v).submatrix (u29Swap I H A) id
        ∀ (w : Fin (2*N+1) → ℂ) (Z : ChainEntries s d t → ℝ),
          grouped s d t Z =
            (∑ k : (Fin (2*N+1) × Bool) × T,
              let z := laurentNodes N k.1.1
              let emb := if k.1.2 then gaussianPlus else gaussianMinus
              (w k.1.1 / 2) • (gaussianEval emb b z (q k.2) •
                chainOutput (t := t) (fun bits i => (M k.2 bits i).map (gaussianEval emb (2*b) z))
                  ((right k.2).map (gaussianEval emb b z)) ((left k.2).map (gaussianEval emb b z)))) →
          let cost := a * (log (G.value (siteBasis s d t) (grouped s d t Z)) / log 2)
          let overhead := L * (log (Fintype.card ((Fin (2*N+1) × Bool) × T)) / log 2)
          cost ≤ base + overhead ∧ cost ≤ original - t * γ / 2 + overhead := by
  intro width
  obtain ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,price⟩ :=
    u29_laurent_node_price (I := I) (H := H) t packed hs hu hsU ord ext terminal hf G a normal ha
  refine ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,?_⟩
  intro base γ original ρ hρ T ft blocks P Q q L₀ R b N M left right w Z eq cost overhead
  have hu8 : 8 ≤ (U:ℝ) := by linarith
  obtain ⟨_,hend,_,_,hm⟩ := stationAbscissa_bounds hs hu8 hsU
  have hb : 0 ≤ base := edgeExpense_nonneg hc₀ hh₀ hend hm
  have saving : base ≤ original - t * γ / 2 :=
    shared_station_saving (d := d) (t := t) hs hu8 hsU rfl vol gap
  have total : cost ≤ base + overhead := by
    unfold cost
    rw [eq]
    refine u29SumTreePrice (J := (Fin (2*N+1) × Bool) × T) (siteBasis s d t) ord ext terminal hf tree G normal ha hb _ ?_
    intro k
    exact price ρ hρ (blocks k.2) (P k.2) (Q k.2) (q k.2) (L₀ k.2) (R k.2)
      b w k.1.1 k.1.2
  exact ⟨total,total.trans (add_le_add saving le_rfl)⟩

#print axioms u29_laurent_sum_price
end Q484.Unnumbered20
