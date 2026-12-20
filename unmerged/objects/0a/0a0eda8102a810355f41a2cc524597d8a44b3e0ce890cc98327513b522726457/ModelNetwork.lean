import Q484.SingleCrystal.ModelPhysical
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
  {H m N s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem StationNetwork.ofRegister {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset (Ideal (RingOfIntegers F)))
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : (Ideal (RingOfIntegers F)) → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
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
        (fun a b => coord a b (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))) 
    (hterms : Nonempty (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)))
    (q : ℕ) (ξ : F)
    (err : Ideal (RingOfIntegers F) → (ι → Fin n) → ℝ)
    (lift : Ideal (RingOfIntegers F) → (ι → Fin n) → F)
    (hlift : ∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) :
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) (Fin A × (I × J)) ((Fin A × (I × J)) ⊕ Fin ρ)) : ℝ)^t

    let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams bits width t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
    ∀ (original : StationStreams bits width t → F)
      (δ overhead tol Dhalf : ℝ),
    log width / log 2 ≤ U →
    (t : ℝ) ≤ 2 * (U:ℝ)^100 → 0 < (t:ℝ) →
    δ = (sqrt (1 + 4 * (((U:ℝ) ^ 20)⁻¹)^2) - 1) / 2 →
    0 < Dhalf → precision * Dhalf ≤ q → 0 ≤ tol →
    ((3 / log 2) * tol + Dhalf⁻¹) * (U:ℝ)^102 ≤ 1 →
    precision ≤ r*degree →
    family.scale * (log (Fintype.card (PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)))) / log 2) ≤ overhead →
    ∀ (a₀ b₀ : ℝ)
    (M : Matrix (Fin 3 → Fin bits → Fin 2) (Fin 2 → Fin width) F)
    (horiginal : original = fun x => pathTensor M x.1 x.2)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (prec : ℕ) (M₀ η : ℝ) (hM₀ : 1 ≤ M₀) (hη : 0 ≤ η)
    (center : ∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ) ^ (-(prec : ℤ)))
    (hentry : ∀ (τ : F →ₐ[ℚ] ℂ) i j, ‖τ (M i j)‖ ≤ M₀)
    (hid : ∀ i j, ‖stationIdentity i j - σ₀ (M i j)‖ ≤ η)
    (hprice : Real.sqrt (Fintype.card (StationStreams bits width t)) *
      (t * η * (1 + η) ^ t) + Fintype.card (F →ₐ[ℚ] ℂ) *
      (2 : ℝ) ^ (-(prec : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams bits width t)) * M₀ ^ t) ≤ a₀),
    loss + Real.sqrt (Fintype.card (StationStreams bits width t)) *
      (2 * coeffMass / (2 : ℝ)^precision) ≤ b₀ →
    a₀ + (∑ v ∈ places, ∑ i, err v i) + b₀ ≤ tol →
    tol < 1 → (3 / Real.log 2) * tol + Dhalf⁻¹ < 1 →
    1 + family.scale * (Real.log 3 / Real.log 2) + overhead < (t : ℝ) * δ / 2 →
    StationNetwork W Φ Z bits width t precision q places ξ original
      (fun v i => ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead coord) t (Y v i τ)) err := by
  intro bits width family degree mass coeffMass loss original δ overhead tol Dhalf
    hdU ht hc hg hD hq htol₀ hnum hprecision ho
    a₀ b₀ M horiginal σ₀ hne prec M₀ η hM₀ hη center hentry hid hprice htail herr htol hsmall hsave
  obtain ⟨c,aux,hc₀,haux,hdim,hgap,build⟩ :=
    physical_model_register (t := t) (I := I) (J := J) imag himag places coord Y hy r B scale
      radius β γ hB hw hw' W Φ Z precision planar hs hu hsU hwidth pack budget hC hbudget hd models
  obtain ⟨dr,di,w,d,p,e,pos,hdeg,hp,hzero,hstar,hcost,hcoeff,happrox⟩ := build lift hlift
  obtain ⟨h0,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  let x := stationAbscissa bits (U:ℝ)
  let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits x (U:ℝ) c aux i.val
  have hbase : 0 ≤ base := edgeExpense_nonneg hc₀ haux hend hmono
  have hmass : 0 ≤ coeffMass := by unfold coeffMass mass; positivity
  refine StationNetwork.ofPlanar W Φ Z bits width t precision q places ξ original _ err
    planar hs hu hsU hwidth hdU ht hc (Finset.range (bits+1))
    (edgeExpense bits x (U:ℝ) c aux) (stationProjection x bits) (stationLength x ((U:ℝ)^20)⁻¹ bits)
    c aux δ hg (fun _ _ => le_rfl) (stationProjectionSum x bits h0)
    (stationLengthSum x bits _ δ h0 hend hmono hg) hdim hgap overhead tol Dhalf hD hq htol₀ hnum
    degree r dr di hprecision w d hdeg p e hp hzero hstar pos base hbase ho hcost ?_
    a₀ b₀ M horiginal σ₀ hne prec M₀ η hM₀ hη center hentry hid hprice
    coeffMass loss hmass hcoeff happrox htail herr htol hsmall hsave
  unfold base
  rw [Fin.sum_univ_eq_sum_range]

#print axioms StationNetwork.ofRegister
end Q484.SingleCrystal
