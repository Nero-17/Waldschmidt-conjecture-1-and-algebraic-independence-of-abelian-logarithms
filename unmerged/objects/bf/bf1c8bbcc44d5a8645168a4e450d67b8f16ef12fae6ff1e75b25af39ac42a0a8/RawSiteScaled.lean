import Q484.SingleCrystal.RawSite
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
theorem rawSiteScaled {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len t m q n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {places : Finset (Ideal (𝓞 F))} {P radius β C D ε : ℝ}
    {endpoint : SliceArray H rows N len F}
    {term : Ideal (𝓞 F) → SliceArray H rows N len (MvPolynomial V F)}
    {d : ℕ} {ii : L} {σ₀ : F →ₐ[ℚ] ℂ} {receiving : Prop}
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space}
    [DecidablePred (pairedProlongation (F := F) L)]
    (a : F) (eq : n = t*d+1)
    (data : RawSite t m q places P radius β C D ε endpoint
      (fun v => (term v).map (fun p : MvPolynomial V F => (MvPolynomial.C a : MvPolynomial V F) * p)) d ii σ₀ receiving)
    (hii : ii ^ 2 = -1) (hd : 0 < Fintype.card (sliceData H rows N len))
    (Y : Ideal (𝓞 F) → (V → Fin n) → (F →ₐ[ℚ] ℂ) →
      ((sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len → ℂ))
    (near : ∀ v ∈ places, ∀ i τ, pairedProlongation L τ →
      ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
        τ ((a • (term v).map (eval (fun a => ((i a).val : F)))) ab.1 ab.2)) - Y v i τ‖ ≤ ε)
    (network : ∀ (ξ : F)
      (err : Ideal (𝓞 F) → (V → Fin n) → ℝ)
      (lift : Ideal (𝓞 F) → (V → Fin n) → F),
      (∀ v ∈ places, ∀ i, ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(P * radius^(β + C + 2))) →
      (∀ v ∈ places, ∀ j, err v j ≤ discTraceError P radius β C D) →
      (∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ)^(-(q : ℤ))) →
      StationNetwork sub form jet (rows*len) (Fintype.card (sliceData H rows N len)) t m q places ξ
        (stationTensor t endpoint) (fun v i => ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead (H := H) (m := rows) (N := N) (s := len) entryRead) t (Y v i τ)) err) :
    StationRows receiving sub form jet m := by

  subst n
  refine RawSite.rows data hii hd Y ?_ network
  intro v hv j τ hτ
  have eqsample : ((term v).map (fun p : MvPolynomial V F => (MvPolynomial.C a : MvPolynomial V F) * p)).map
      (eval (fun i => ((j i).val : F))) = a • (term v).map (eval (fun i => ((j i).val : F))) := by
    ext x y
    simp only [Matrix.map_apply, map_mul, MvPolynomial.eval_C, Matrix.smul_apply, smul_eq_mul]
  rw [eqsample]
  exact near v hv j τ hτ

#print axioms rawSiteScaled
end Q484.SingleCrystal
