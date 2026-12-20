import Q484.HeightFull.ChosenMatrix
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
set_option autoImplicit false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem receive_batch_of_matrix {I J F X Y : Type} [Field F] [NumberField F]
[Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
[Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
(row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

{Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
    {Letter Words : Type} [Fintype Words] [DecidableEq Words]
    (c₀ : I → F) (height bits decay : ℝ) (hh : 0 ≤ height) (hb : 0 ≤ bits) (hd : 0 < decay)
    (base₀ N₀ factor₀ dOp dEnd jOp jEnd : ℕ)
    (AO BO : ℝ) (hAO : 1 ≤ AO) (hBO : 0 ≤ BO)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖(algebraMap ℚ_[p] (receiveField F p place v)) (x (.inl j))‖ ≤ R₀ v (.inl j) * (2:ℝ)^(-decay))
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * (2:ℝ)^(-decay))
    (z : F) (ops : Letter → Matrix X X F)
    (out : ∀ v, Word I J r → Matrix Y X (receiveField F p place v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (algebraMap F (receiveField F p place v)) =
      ∑ w, pureCoordinates (2*r) (direction I J (receiveField F p place v)) w • out v w)
    (words : Words → List Letter) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (model : ∀ v, Letter → Matrix X X (receiveField F p place v))
    (hop : ∀ v l i j, ‖algebraMap F (receiveField F p place v) (ops l i j) - model v l i j‖ ≤
      (2 : ℝ)^(-41 * markedPrecision height bits t))
    (hβ : BO*(AO^length*BO) ≤ (2 : ℝ)^bits) 
    (hp : ∀ v l, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dOp jOp AO (model v l))
    (ho : ∀ v w, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dEnd jEnd BO (out v w))
    (hi₀ : ∀ v, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dEnd jEnd BO
      (input.map (algebraMap F (receiveField F p place v))))
    (hdeg : (seriesCutOrder decay (markedPrecision height bits t)) + (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) + fixedDegree row col r f a ≤ d)
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*(seriesCutOrder decay (markedPrecision height bits t)) ≤ cap)
    (h₄ : (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ (seriesCutOrder decay (markedPrecision height bits t)) (dEnd+(length*dOp+dEnd)) (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance) :
    let cut := seriesCutOrder decay (markedPrecision height bits t)
    let degree₀ := dEnd+(length*dOp+dEnd)
    let jetDegree := max degree₀ (jEnd+(length*jOp+jEnd))
    let A := z • sliceMatrix ops words left input
    let φ : ∀ v, MvPolynomial (MarkParam I J) F →+* receiveField F p place v := fun (v : ↥(primesOverFinset place (𝓞 F))) => (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp
      (MvPolynomial.map (algebraMap F (receiveField F p place v)))
    ∃ Term : Type, ∃ series : Ideal (𝓞 F) → (Words × Y) → Y → Word I J r → MarkSeries I J F Term,
    (∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree) := by
  intro cut degree₀ jetDegree A φ
  obtain ⟨Term,series,hA,coeff,degree,integral⟩ := MatrixExpansion.station_receive r
    (primesOverFinset place (𝓞 F)) c₀ (receiveField F p place) φ R₀
    (fun v => algebraMap F (receiveField F p place v)) z ops out input left hleft words length hl
    model height bits t hb hop hβ hp ho hi₀ pos₀ hAO hBO
  exact ⟨Term,series,integral⟩
end
end Q484.HeightGrid
