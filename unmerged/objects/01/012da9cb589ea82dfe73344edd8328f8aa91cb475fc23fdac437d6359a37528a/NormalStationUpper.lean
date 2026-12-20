import Q484.ExtensionsFull.Upper
import Q484.Unnumbered20.NormalStationChain
import Q484.Unnumbered20.NormalStationOriginal
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper Real
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem normal_station_upper {I H T : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r s d t digits : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (c aux : ℝ)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹) :
    let σ := EntryLabels Unit digits B
    let State := Fin A × (I × H)
    ∀ (mainBlock : T → (Fin s → Fin 2) → ℕ → Matrix State State σ)
      (rowFactor : T → (Fin s → Fin 2) → ℕ → Matrix State (Fin ρ) σ)
      (colFactor : T → (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) State σ)
      (rightEnd : T → Matrix State (EndIndex s d) σ)
      (leftEnd : T → Matrix (EndIndex s d) State σ),
    (∀ k (z : σ → ℂ), (∀ i b, entryMask i = some b → z i = if b then 1 else 0) →
    ∀ (_hr : 0 < r) (a base : ℝ) (_ha : 0 < a) (_hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (_hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (_mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (_mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (_add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (_nonneg : ∀ n T, 0 ≤ χ n T)
    (_scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (_bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)),
    φ (chainOutput (fun w i => (mainBlock k w i).map z +
      (rowFactor k w i).map z * (colFactor k w i).map z) ((rightEnd k).map z) ((leftEnd k).map z))
      ≤ exp (base * log 2 / a)) →
    ∀ k (z : σ → ℂ), (∀ i x, entryMask i = some x → z i = if x then 1 else 0) →
    ∀ f, targetImages targets f → ∀ (G : OrdinarySystem (ChainSites s)) (a : ℝ),
      ProbeNormal f.cost (chainPosition s U) G a → 0 < a →
      G.value (siteBasis s d t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp ((t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c aux i.val) *
          log 2 / a) := by
  intro σ State mainBlock rowFactor colFactor rightEnd leftEnd upper k z hz f hf G a normal ha
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) hu) hsU
  let sums := fun n : ℕ => G.siteSum (fun i => Fin n → siteBasis s d t i)
    (Fin (n * (t*s*((r-1)^2)) + 1))
  refine upper k z hz hrepeat a _ ha
    (edgeExpense_nonneg hc₀ haux₀ hend hmono) (G.value (siteBasis s d t)) (G.nonneg _)
    (fun n => G.value (fun i => Fin n → siteBasis s d t i))
    (fun n => (sums n).ψ) (G.power _) (fun n => (sums n).mono)
    (fun n => (sums n).add) (fun n => (sums n).nonneg) (fun n => (sums n).scalar) ?_
  intro M D R L bit rank
  let V : SiteTensor s d t := chainOutput (fun w j =>
    Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ) (M w j) + D w j) R L
  have price := normal_station_original ord hf normal V
    (edgeExpense_nonneg (t := t) hc₀ haux₀ hend hmono)
    (fun E b full hb => normal_station_chain hs hu hsU ord ext terminal hf full hb
      c aux hc₀ haux₀ hc hcard haux hrank M D R L bit rank)
  rcases (G.nonneg (siteBasis s d t) V).eq_or_lt with hz' | hv
  · exact hz'.ge.trans (exp_pos _).le
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ h2, mul_comm a] at price
  rw [← log_le_log_iff hv (exp_pos _), log_exp]
  exact (le_div_iff₀ ha).mpr price

#print axioms normal_station_upper
end Q484.Unnumbered20
