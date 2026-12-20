import Q484.HeightFull.ChosenIdealDenominator
import Q484.HeightFull.ChosenSampledResidual
import Q484.HeightFull.ChosenSampledDivisors
import Q484.SignedFull.DirectGridRawBudget
open Q484.Signed.Direct Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Smooth Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem receive_batch_of_ideal_priced_grid [Nonempty (MarkParam I J)] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
    {Words S : Type} {m s : ℕ} [Fintype Words] [DecidableEq Words]
    (letters : ↥(primesOverFinset place (𝓞 F)) → S → Matrix X X (MvPolynomial (MarkParam I J) F))
    (raw : S → Matrix X X F) (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    (z : F) (words : Words → List (Fin (m*s) × Bool)) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (jetDegree : ℕ) (hdeg : jetDegree + fixedDegree row col r f a ≤ d)
    (height : ℝ) (hh : 0 ≤ height)
    {n deg len : ℕ}
    (hlen : ∀ w, (words w).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)
    (hjet : n*(len*deg) ≤ jetDegree)
    (hl : ∀ t z, (digits t z).length ≤ len)
    (D : Ideal (𝓞 F)) (hD : D ≠ ⊥)
    (hclear : let poly := fun (v : ↥(primesOverFinset place (𝓞 F))) t =>
        (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) •
          sampledOps (letters v) digits u t j) + (c t).map C
      ∀ v i j w, gridIdealClear D (gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input v i j w))
    (A b M P : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hprec : gridRawPrecision height (A+(b+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ P)
    (hw : ∀ v t j, j ∈ T → ‖algebraMap F (receiveField F p place v) (w t j)‖ ≤ (2:ℝ)^b)
    (hcor : ∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1))
    (hz : ∀ v, ‖algebraMap F (receiveField F p place v) z‖ ≤ (2:ℝ)^A)
    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (algebraMap F (receiveField F p place v) (raw l i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))
    (hout : ∀ v letter i j, ‖algebraMap F (receiveField F p place v) (out letter i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1))
    (hin : ∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1))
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
    (denCost : (t : ℝ) * (normalizedLogNorm D / Real.log 2 + Real.logb 2 (gridDenominator row col r f a : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    : let poly := fun (v : ↥(primesOverFinset place (𝓞 F))) t =>
        (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) •
          sampledOps (letters v) digits u t j) + (c t).map C
      let ops := fun t => (∑ j ∈ T, w t j • ((digits t (u t j)).map raw).prod) + c t
      matrixResidual (L := L) row col r f a p place x t d 0 jetDegree q
        (z • sliceMatrix ops words (directionEndpoint r out) input)
        mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁
        (gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input) := by
  intro poly ops
  have hB := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb)
    (one_le_pow₀ (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hM) (n := len+1))
  have hd : 0 ≤ (2:ℝ)^b * ((2:ℝ)^(-40*P) * ((2:ℝ)^M)^len) := by positivity
  have hsize := (gridRawSize A b M len n).le
  have herr := gridRawError hM (by positivity) (by positivity) hsize hprec
  have data : ∀ v t i j, localPair ((2:ℝ)^b*((2:ℝ)^M)^(len+1))
      ((2:ℝ)^b*((2:ℝ)^(-40*P)*((2:ℝ)^M)^len))
      (algebraMap F (receiveField F p place v) (ops t i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (poly v t i j))) := by
    intro v t i j
    have h := sampled_ops_pair (algebraMap F (receiveField F p place v))
      ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) (letters v) raw digits u w c T
      (by positivity : 0 ≤ (2:ℝ)^b) (by positivity : 0 ≤ (2:ℝ)^(-40*P)) (hw v) (hcor v)
      (Real.one_le_rpow (by norm_num) hM) hl (pair v) t i j
    simp only [weighted_entries (letters v)] at h
    exact h
  have dg (v) : ∀ t i j, (poly v t i j).totalDegree ≤ len*deg :=
    sampled_degree (letters v) (fun t a => digits t (u t a)) w c T
      (fun t a _ => hl t (u t a)) (degBound v)
  let P := gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input
  have degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ jetDegree := by
    intro v hv i j w
    unfold P
    rw [gridPolynomial_at _ poly z words out input ⟨v,hv⟩]
    exact (right_slice_degree (poly ⟨v,hv⟩) words out input z (dg _) hlen w i j).trans hjet
  have hleft : ∀ v i j, ‖algebraMap F (receiveField F p place v) (directionEndpoint r out i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1) := by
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
    ops hB hd (hz v) hlen (data v) (hout v) (hleft v) (hin v) hsize herr
  exact receive_batch_of_ideal_polynomial (L := L) row col r f a p place x t d _ jetDegree hdeg degree _
    height (A+(b+M*((len:ℝ)+1))*((n:ℝ)+2)) hh (by positivity) (fun v => (localData v).1) (fun v => (localData v).2)
    q e den hden hheight mult hmult hc imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ
    radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable
    hrad₁ η hη hη' ht D hD (fun v _ => hclear v) fieldCost hqcost denCost
    tolerance htolerance

#print axioms receive_batch_of_ideal_priced_grid
end
end Q484.HeightGrid
