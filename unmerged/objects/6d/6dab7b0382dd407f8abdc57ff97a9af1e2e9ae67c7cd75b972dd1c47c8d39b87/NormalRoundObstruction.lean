import Q484.Unnumbered20.NormalRoundArray
import Q484.Unnumbered20.NormalStationEnd
import Q484.Unnumbered20.CommonPhysical
import Q484.TraceFull.Conclusion
namespace Q484.Unnumbered20
open Q484.TraceFull
open Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {L σ : Type} [Fintype L]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 4096 in
theorem normal_round_obstruction {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → E)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (r : ℕ) (B scale radius β η : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + η + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + η + 2)) ≤ 2^r)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (U c h γ K len base : ℝ) (hb : 0 ≤ base)
    (tree : Q484.Perimeter.TreeSpan (chainPosition (m*s) U) Set.univ len)
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (D : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I J σ)
    (Q : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix J I σ)
    (R : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix I (EndIndex (m*s) (Fintype.card (sliceData H m N s))) σ)
    (A : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) I σ)
    (z : σ → ℂ) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) (j : SliceSlot H m N s), good k.1.val k.2.1 k.2.2 → ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (upper : ∀ k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      ∀ f, targetImages targets f → ∀ (G : OrdinarySystem (ChainSites (m*s))) (a : ℝ),
        ProbeNormal f.cost (chainPosition (m*s) U) G a → 0 < a →
        G.value (siteBasis (m*s) (Fintype.card (sliceData H m N s)) t)
          (chainOutput (fun u i => (D k u i).map w + (P k u i).map w * (Q k u i).map w)
          ((R k).map w) ((A k).map w)) ≤ exp (base * log 2 / a))
    (precision : ℕ) (overhead : ℝ) (hM : 0 ≤ base + overhead)
    (q : ℕ) (hd : 0 < (Fintype.card (sliceData H m N s))) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (hs : 0 < m*s) (hu : 40 ≤ U) (hsU : ((m*s : ℕ) : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : c + h ≤ ((m*s : ℕ) : ℝ) + log (Fintype.card (sliceData H m N s)) / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ ((m*s : ℕ) : ℝ) - 2 * h)
    (hk : K ≤ U^3) (hl : len ≤ K) (ht : U^100 ≤ (t : ℝ))
    (hcard : siteDiameter (chainPosition (m*s) U) *
      (log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)) / log 2) ≤ K * U^101)
    (tol Dhalf : ℝ) (hD : 0 < Dhalf) (hq' : precision * Dhalf ≤ q)
    (hsmall : ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1)
    (hover : overhead ≤ K * U)
    (hbase : base = (t : ℝ) * ∑ i : Fin (m*s+1), edgeExpense (m*s) (stationAbscissa (m*s) U) U c h i.val)
    (a₀ u : ℝ) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
    precision ≤ r * degree →
    len * (log (Fintype.card (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    TraceConclusion q t places scale radius β η u a₀ good (stationRead coord) Y
      (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) →
    False := by
  intro degree mass coeffMass loss hprecision ho herr conclusion
  obtain ⟨lift,G,valid,hG,heval⟩ := conclusion
  let test := fun V : SiteTensor (m*s) (Fintype.card (sliceData H m N s)) t =>
    ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem (ChainSites (m*s))) (a : ℝ),
      ProbeNormal f.cost (chainPosition (m*s) U) Q a → 0 < a →
      Q.value (siteBasis (m*s) (Fintype.card (sliceData H m N s)) t) V ≤ exp (base * log 2 / a)
  obtain ⟨re,im,w,d,p,e,pos,hdeg,hp,hzero,hstar,main,hcoeff,happrox⟩ :=
    commonPhysicalNetwork (H := H) (m := m) (N := N) (s := s) (t := t)
      good places coord Y stable hy r B scale radius β η hB hw hw' test base hb
      mask i₀ i₁ h₀ h₁ D P Q R A z hm hz hr he upper lift valid
  have hn : 0 ≤ coeffMass := by unfold coeffMass mass; positivity
  have hround := normal_round_array (m*s) (Fintype.card (sliceData H m N s)) t precision
    base overhead U len hb degree r re im hprecision w d hdeg p e hp hzero hstar pos
    targets ord ext terminal tree ho main _ coeffMass loss hn hcoeff happrox
  let Z := fun j : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t =>
    (pairedTruncation degree r precision (fun i => gaussianDigit r (re i) (im i))
      (networkPower t w d (pos j))).re
  have hr' := (heval (Z ∘ streamEntries _ _ _)).trans
    ((add_le_add le_rfl hround.2.1).trans herr)
  have models := hround.2.2
  rw [hbase] at models hM
  exact normal_station_end hs hu hsU hd hg hdim hgap targets ord ext terminal tree hk hl ht hcard
    hprecisionPos hq hD hq' hsmall hover Z G hround.1 hG hr' hM models

#print axioms normal_round_obstruction
end Q484.Unnumbered20

