import Q484.HeightFull.ChosenMatrixBatch
import Q484.SignedFull.ClearSliceTerms
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem receive_batch_of_polynomial [Nonempty (MarkParam I J)] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (jetDegree : ℕ) (hdeg : jetDegree + fixedDegree row col r f a ≤ d)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ jetDegree)
    (A : Matrix X Y F) (height bits : ℝ) (hh : 0 ≤ height) (hb : 0 ≤ bits)
    (coeff : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w,
      ‖eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        (P v.val i j w))‖ ≤ (2:ℝ)^bits)
    (hA : ∀ v i j, ‖algebraMap F (receiveField F p place v) (A i j) - ∑ w,
      eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        (P v.val i j w)) * pureCoordinates (2*r) (direction I J (receiveField F p place v)) w‖ ≤ (2 : ℝ)^(-(height + (t : ℝ)*bits)))
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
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
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (clear : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      clearsGrid (base₀^(degree₀+jetDegree)*N₀^(degree₀+jetDegree)) (P v i j w))
    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) 
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ 0 degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    : matrixResidual (L := L) row col r f a p place x t d 0 jetDegree q A mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁ P := by
  let decay := height + ((t:ℝ)+1)*bits + 1
  have hd : 0 < decay := by unfold decay; positivity
  have hratio : 0 < (2:ℝ)^(-decay) := by positivity
  let R := fun (v : ↥(primesOverFinset place (𝓞 F))) j =>
    ‖algebraMap ℚ_[p] (receiveField F p place v) (x j)‖ / (2:ℝ)^(-decay)
  let series := fun v i j w => MarkSeries.polyConstant (P v i j w)
  unfold matrixResidual
  refine receive_batch_of_series (L := L) row col r f a p place x t d P series 0 0 jetDegree
    (by simpa using hdeg) ?_ ?_ A (fun _ => (2:ℝ)^bits) (fun _ => (2:ℝ)^(-decay))
    (fun _ => bits) (fun _ => decay) height hh (fun _ => Real.one_le_rpow (by norm_num) hb)
    (fun _ => hratio.le) (fun _ => hb) (fun _ => hd) (fun _ => le_rfl) (fun _ => le_rfl)
    ?_ R (fun _ _ => div_nonneg (norm_nonneg _) hratio.le) ?_ ?_ ?_ ?_ q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ radius read polar modulus hmodulus
    v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀
    degree₀ hbase₀ hN₀ ?_ cap h₁ h₂ (by simp) h₄ h₅ fieldCost hqcost denCost tolerance htolerance
  · intro v hv i j w
    simp [series,jetCut,MarkSeries.polyConstant_layer]
  · intro v hv i j w h _ b _
    exact degree v hv i j w
  · intro v
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact le_add_of_nonneg_right zero_le_one
  · intro v j
    unfold R
    rw [div_mul_cancel₀ _ hratio.ne']
  · intro v i
    simp only [Pi.zero_apply,map_zero,norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hratio.le) hratio.le
  · intro v i j w h b hb'
    have hz : h = 0 := by
      by_contra hn
      simp [series,MarkSeries.polyConstant,hn] at hb'
    subst h
    simpa [series,MarkSeries.polyConstant] using coeff v i j w
  · intro v i j
    simpa [series,MarkSeries.polyConstant_layer,apply_ite] using hA v i j
  · intro v hv i j w
    exact MarkSeries.polyConstant_integral _ (clear v hv i j w) dvd_rfl (by simp) (by simp)

#print axioms receive_batch_of_polynomial
end
end Q484.HeightGrid
