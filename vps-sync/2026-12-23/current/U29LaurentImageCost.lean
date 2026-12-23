import U29LaurentSumPrice
import U29LaurentSelectorCard
import Q484Recovery059
import Q484.Perimeter.Uniform
import Q484.Spectral.TargetGeometry
import Q484.ExtensionsFull.Upper
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

open scoped NumberField
open Module

theorem u29_laurent_image_cost {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] {A s d U : ℕ}
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (cardF cardL : ℕ)
    (packed : PackedWidths A (Fintype.card I) (Fintype.card H) s d U)
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : s ≤ U)
    (hpCard : places.card ≤ finrank ℚ F)
    (hdCard : finrank ℚ F ≤ 2^(cardF * U))
    (hlCard : Fintype.card L ≤ 2^(cardL * U))
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets) :
    let t := U^100
    let b : ℕ := 2^U
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let width := ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊
    let γ := (Real.sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    let original := ∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
      δ (chainPosition s U '' edgeSupport j)
    let bound := original - t * γ / 2 + 3 * ((103:ℝ)+cardF+cardL+cardF) * U
    ∀ (ρ : ℕ), ρ ≤ width →
    ∀ (blocks : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
      (P : T → Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
      (Q : T → Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
      (q : T → GaussianInt[X])
      (L₀ : T → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
      (R : T → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X]),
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
        0 ≤ bound ∧ ∀ f : ProbeImage, targetImages targets f →
          f.cost (ChainSites s) (chainPosition s U) (siteBasis s d t) (grouped s d t Z) ≤ bound := by
  intro t b T width γ original bound ρ hρ blocks P Q q L₀ R N M left right w Z eq
  have hu' : 40 ≤ (U:ℝ) := by exact_mod_cast hu
  have hsU' : (s:ℝ) ≤ U := by exact_mod_cast hsU
  have hbound : 0 ≤ bound := by
    obtain ⟨r,c,h,_,_,hc₀,hh₀,vol,gap,_⟩ :=
      packedStationBounds (I := I) (H := H) packed
    have hu8 : 8 ≤ (U:ℝ) := by linarith only [hu']
    obtain ⟨_,hend,_,_,hm⟩ := stationAbscissa_bounds hs hu8 hsU'
    let base := (t:ℝ) * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val
    have hb : 0 ≤ base := edgeExpense_nonneg hc₀ hh₀ hend hm
    have saving : base ≤ original - t * γ / 2 :=
      shared_station_saving (d := d) (t := t) hs hu8 hsU' rfl vol gap
    exact add_nonneg (hb.trans saving) (by positivity)
  refine ⟨hbound, ?_⟩
  intro f hf
  by_cases hz : grouped s d t Z = 0
  · obtain ⟨X,hX,u,p,hp⟩ := hf
    rw [hz, hp.value, (ord X hX).zero, mul_zero]
    exact hbound
  obtain ⟨G,a,normal⟩ := (targetGeometry targets ord).normal f hf (ChainSites s) (chainPosition s U)
  rw [normal.value (siteBasis s d t) _ hz]
  rcases normal.nonneg.eq_or_lt with he | ha
  · rw [← he, zero_mul]
    exact hbound
  have tree : Q484.Perimeter.TreeSpan (chainPosition s U) Set.univ (1 + 2*γ) :=
    (stationActual059 hs hu' hsU').2.2.2
  have upper : 1 + 2*γ ≤ 3 := by
    have hu1 : 1 ≤ (U:ℝ)^20 := one_le_pow₀ (by linarith only [hu'])
    have hi := inv_le_one_of_one_le₀ hu1
    have hsq := pow_le_one₀ (by positivity : 0 ≤ ((U:ℝ)^20)⁻¹) hi (n := 2)
    have hroot : Real.sqrt (1+4*(((U:ℝ)^20)⁻¹)^2) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsq]⟩
    unfold γ
    linarith only [hroot]
  have charge := (u29_laurent_selector_card (L := L) places U s cardF cardL
    hu hsU hpCard hdCard hlCard).2.2.2 (1+2*γ) tree.nonneg upper
  obtain ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,price⟩ :=
    u29_laurent_sum_price (I := I) (H := H) t packed hs hu' hsU' ord ext terminal hf G a normal ha tree
  exact (price ρ hρ T blocks P Q q L₀ R b w Z eq).2.trans (add_le_add le_rfl charge)

#print axioms u29_laurent_image_cost
end Q484.Unnumbered20
