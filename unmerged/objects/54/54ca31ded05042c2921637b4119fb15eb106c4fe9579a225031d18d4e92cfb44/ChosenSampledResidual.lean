import Q484.HeightFull.ChosenClearedGrid
import Q484.HeightFull.ChosenSampledGrid
open Q484.Signed.Direct Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem receive_batch_of_sampled_grid [Nonempty (MarkParam I J)] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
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
    (height bits : ℝ) (hh : 0 ≤ height) (hb : 0 ≤ bits)
    {n deg len da dw de dc dout dop din denom : ℕ}
    (hlen : ∀ w, (words w).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)
    (hjet : n*(len*deg) ≤ jetDegree)
    (hl : ∀ t z, (digits t z).length ≤ len)
    (hletters : ∀ v t i j, clearsGrid da (letters v t i j))
    (hwc : ∀ t j, j ∈ T → ∃ z : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F z)
    (hcc : ∀ t i j, ∃ z : 𝓞 F, (de : F) * c t i j = algebraMap (𝓞 F) F z)
    (hwop : dw*da^len ∣ dop) (hdc : de ∣ dop)
    (ho : ∀ b i j, ∃ a : 𝓞 F, (dout : F) * out b i j = algebraMap (𝓞 F) F a)
    (hiDen : ∀ i j, ∃ a : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F a)
    (hcDen : ∃ a : 𝓞 F, (dc : F) * z = algebraMap (𝓞 F) F a)
    (hdenom : 0 < denom)
    (divides : sliceDenom dc dout dop din n ∣ denom)
    (B D δ R : ℝ) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hw : ∀ v t j, j ∈ T → ‖algebraMap F (receiveField F p place v) (w t j)‖ ≤ B)
    (hcor : ∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ B*D^(len+1)) (hd : 0 ≤ δ)
    (hz : ∀ v, ‖algebraMap F (receiveField F p place v) z‖ ≤ R)
    (pair : ∀ v l i j, localPair D δ (algebraMap F (receiveField F p place v) (raw l i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))
    (hout : ∀ v b i j, ‖algebraMap F (receiveField F p place v) (out b i j)‖ ≤ B*D^(len+1))
    (hin : ∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ B*D^(len+1))
    (hsize : R*(B*D^(len+1))^(n+2) ≤ (2:ℝ)^bits)
    (herr : R*((B*(δ*D^len))*(B*D^(len+1))^(n+1)) ≤ (2:ℝ)^(-(height+(t:ℝ)*bits)))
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
    : let poly := fun (v : ↥(primesOverFinset place (𝓞 F))) t =>
        (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) •
          sampledOps (letters v) digits u t j) + (c t).map C
      let ops := fun t => (∑ j ∈ T, w t j • ((digits t (u t j)).map raw).prod) + c t
      matrixResidual (L := L) row col r f a p place x t d 0 jetDegree q
        (z • sliceMatrix ops words (directionEndpoint r out) input)
        mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁
        (gridPolynomial (primesOverFinset place (𝓞 F)) poly z words out input) := by
  intro poly ops
  have data := fun v => sampled_grid_inputs (algebraMap F (receiveField F p place v))
    ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) (letters v) raw digits u w c T
    (zero_le_one.trans hB) hd (hw v) (hcor v) hD hl (pair v) (degBound v)
    (hletters v) hwc hcc hwop hdc
  exact receive_batch_of_cleared_grid (L:=L) row col r f a p place x t d poly z words out input ops
    jetDegree hdeg height bits hh hb hlen (fun v l i j => (data v l i j).1) hjet
    (fun v l i j => (data v l i j).2.1) ho hiDen hcDen hdenom divides
    (B*D^(len+1)) (B*(δ*D^len)) R (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hD))
    (mul_nonneg (zero_le_one.trans hB) (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) _)))
    hz (fun v l i j => (data v l i j).2.2) hout hin hsize herr q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ radius read polar modulus hmodulus
    v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht fieldCost hqcost
    denCost tolerance htolerance

#print axioms receive_batch_of_sampled_grid
end
end Q484.HeightGrid
