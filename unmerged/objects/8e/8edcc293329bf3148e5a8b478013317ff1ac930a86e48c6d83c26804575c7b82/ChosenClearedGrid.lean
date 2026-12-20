import Q484.HeightFull.ChosenDenominator
import Q484.HeightFull.ChosenPolynomial
import Q484.HeightFull.ChosenGridCost
import Q484.SignedFull.DirectGridResidual
open Q484.Signed.Direct Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem receive_batch_of_cleared_grid [Nonempty (MarkParam I J)] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
    {Words Z : Type} [Fintype Words] [DecidableEq Words]
    (poly : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : Words → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (ops : Z → Matrix X X F)
    (jetDegree : ℕ) (hdeg : jetDegree + fixedDegree row col r f a ≤ d)
    (height bits : ℝ) (hh : 0 ≤ height) (hb : 0 ≤ bits)
    {n deg dc dout dop din denom : ℕ}
    (hlen : ∀ w, (words w).length ≤ n)
    (degBound : ∀ v t i j, (poly v t i j).totalDegree ≤ deg)
    (hjet : n*deg ≤ jetDegree)
    (hop : ∀ v t i j, clearsGrid dop (poly v t i j))
    (ho : ∀ b i j, ∃ a : 𝓞 F, (dout : F) * out b i j = algebraMap (𝓞 F) F a)
    (hiDen : ∀ i j, ∃ a : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F a)
    (hcDen : ∃ a : 𝓞 F, (dc : F) * z = algebraMap (𝓞 F) F a)
    (hdenom : 0 < denom)
    (divides : sliceDenom dc dout dop din n ∣ denom)
    (B δ R : ℝ) (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hz : ∀ v, ‖algebraMap F (receiveField F p place v) z‖ ≤ R)
    (pair : ∀ v l i j, localPair B δ (algebraMap F (receiveField F p place v) (ops l i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (poly v l i j))))
    (hout : ∀ v b i j, ‖algebraMap F (receiveField F p place v) (out b i j)‖ ≤ B)
    (hin : ∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ B)
    (hsize : R*B^(n+2) ≤ (2:ℝ)^bits)
    (herr : R*(δ*B^(n+1)) ≤ (2:ℝ)^(-(height+(t:ℝ)*bits)))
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
    (ht : 0 < t)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * Real.logb 2 ((denom * gridDenominator row col r f a : ℕ) : ℝ) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    : matrixResidual (L := L) row col r f a p place x t d 0 jetDegree q
      (z • sliceMatrix ops words (directionEndpoint r out) input)
      mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁
      (gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input) := by
  let P := gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input
  have degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ jetDegree := by
    intro v hv i j w
    unfold P
    rw [gridPolynomial_at _ poly z words out input ⟨v,hv⟩]
    exact (right_slice_degree (poly ⟨v,hv⟩) words out input z (degBound _) hlen w i j).trans hjet
  have clear : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, clearsGrid denom (P v i j w) := by
    intro v hv i j w
    unfold P
    rw [gridPolynomial_at _ poly z words out input ⟨v,hv⟩]
    exact (clearsGrid.slice (hop ⟨v,hv⟩) (ho w) hiDen hcDen hlen i j).dvd divides
  have hleft : ∀ v i j, ‖algebraMap F (receiveField F p place v) (directionEndpoint r out i j)‖ ≤ B := by
    intro v i j
    have eq := congrArg (fun M => M i j) (Direct.receive_endpoint r
      (algebraMap F (receiveField F p place v)) 1 out)
    simp only [one_smul,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at eq
    rw [eq]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_le_one.trans hB)
    intro w _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (direction_norm r w)).trans (hout v w i j)
  have localData := fun v => gridResidual r _ poly z words out input v
    (algebraMap F (receiveField F p place v)) ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
    ops hB hd (hz v) hlen (pair v) (hout v) (hleft v) (hin v) hsize herr
  exact receive_batch_of_cleared_polynomial (L := L) row col r f a p place x t d _ jetDegree hdeg degree _
    height bits hh hb (fun v => (localData v).1) (fun v => (localData v).2)
    q e den hden hheight mult hmult hc imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ
    radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable
    hrad₁ η hη hη' ht denom hdenom clear fieldCost hqcost denCost
    tolerance htolerance

#print axioms receive_batch_of_cleared_grid
end
end Q484.HeightGrid
