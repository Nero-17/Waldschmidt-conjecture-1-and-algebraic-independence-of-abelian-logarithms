import Q484.SingleCrystal.ModelMain
import Q484.SingleCrystal.ModelRoundMask
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
  {H m N s t n : ℕ} {V ι : Type} [Fintype ι] [DecidableEq ι]


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem physical_model_register {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (hy : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ))))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Λ : Type} (W : Submodule ℂ Space) (Φ : Space →L[ℂ] ℂ) (Z : Λ → Space) (precision : ℕ)
    {A ρ U : ℕ} {Γ : Type*}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ (U:ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ U)
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) U A (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^r ≤ B)
    (hd : budget ≤ 2^r)
    (models : ∀ k : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ),
      RegisterModel J I H m N s A r ρ B budget 0
        (fun a b => coord a b (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))) :
    let family := planar.stations hs hu hsU
    let G := imageSystem family.chain (Fintype.card (sliceData H m N s)) t
    let diam := family.scale
    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
    c + aux ≤ ((m*s:ℕ):ℝ) + log (Fintype.card (sliceData H m N s))/log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ ((m*s:ℕ):ℝ) - 2*aux ∧
    let base := (t:ℝ) * ∑ i : Fin ((m*s)+1), edgeExpense (m*s) (stationAbscissa (m*s) (U:ℝ)) (U:ℝ) c aux i.val
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) (Fin A × (I × J)) ((Fin A × (I × J)) ⊕ Fin ρ)) : ℝ)^t
    ∀ lift : V → (ι → Fin n) → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ (digitsRe digitsIm : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B → Fin (2*r+1) → ℤ)
      (w : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B) ℤ)
      (d : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B) ℤ),
      ∃ p : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ,
    ∃ pos : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → Fin t → SliceSlot H m N s,
    (∀ x, (networkPower t w d x).totalDegree ≤ degree) ∧
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j))) ∧
    (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : Λ → Space, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(precision^4))⁻¹) →
      ∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (systemValue G (Fintype.card (sliceData H m N s)) t b (fun j => ∏ i, (p k (pos ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t w d
        (pos (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : ι → Fin n,
      ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead coord) t (Y v i τ)) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
          (networkPower t w d (pos (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree))) := by

  intro family G diam
  letI := planar.inhabitedSystems
  obtain ⟨c,aux,hc,haux,hdim,hgap,mask⟩ :=
    modelRoundMask (t := t) (I := I) (H := J) planar hs hu hsU hwidth pack budget hC hbudget hd
      (fun k : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) =>
        fun a b => coord a b (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ))) models
  refine ⟨c,aux,hc,haux,hdim,hgap,?_⟩
  intro base
  obtain ⟨D,P,Q,R,M,z,hm,hz,hr,he,upper⟩ := mask
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  exact physical_model_main (t := t) imag himag places coord Y hy r B scale radius β γ hB hw hw'
    W Φ Z precision G diam base family.bounds.1 (edgeExpense_nonneg hc haux hend hmono)
    entryMask (.inl false) (.inl true) rfl rfl D P Q R M z hm hz hr he
    (fun _ _ _ _ _ => upper)

#print axioms physical_model_register
end Q484.SingleCrystal
