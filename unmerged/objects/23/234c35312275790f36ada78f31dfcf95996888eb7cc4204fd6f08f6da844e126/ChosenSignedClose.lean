import Q484.JointCrystal.ManyArithmeticClose
import Q484.HeightFull.ChosenSignedEntries
import Q484.HeightFull.ChosenSignedSliceDegree
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open NumberField MvPolynomial Filter Q484.Scales
open scoped NumberField Classical

open Q484.Signed.Direct Q484.HeightGrid Q484.Upper
set_option maxHeartbeats 3200000 in
theorem chosen_signed_close {m D : ℕ → ℕ} (scale : PaperScale m D)
    (u e l w : ℕ) (hu : 0 < u) {b c g : ℝ} (hb₀ : 0 < b) (hc₀ : 0 ≤ c) (hg : b+c+3 < g) :
    ∀ᶠ n in atTop, ∀ {F I J S E Z₀ W₀ X₀ Y₀ : Type} [NormedField E] [CharZero E]
    [Fintype S] [DecidableEq S] {N : ℕ}
    (k : ℕ) (Bₚ : S → Frame E) (a₀ : ManyNode S N) (fp fa : E) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W₀] [DecidableEq W₀] [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀]
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (τ : ∀ v, K v →+* E) (hτ : ∀ v z, ‖τ v z‖ = ‖z‖)
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (t shift n₀ deg₀ : ℕ) (marks : MarkIndex I J → E) (hbₚ : ∀ s, (Bₚ s).det = 1)
    (endpoint : Matrix (W₀ × Y₀) Y₀ F)
    (op : Ideal (𝓞 F) → Z₀ → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W₀ → List Z₀) (out : Matrix Y₀ X₀ F) (input : Matrix X₀ Y₀ F)
    (x : ∀ v, SignedSlot I J S → K v) (hx : ∀ v, τ v ∘ x v = finalJetSignedPoint shift marks Bₚ a₀ fp fa)
    (B P : ℝ) (hb : 1 ≤ B) (hP : 0 ≤ P)
    (hdeg : ∀ v : ↥s, ∀ z i j, (op v.val z i j).totalDegree ≤ deg₀)
    (hlen₀ : ∀ l, (words l).length ≤ n₀) (hsize : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B),
    let d := 1+2*k+n₀*deg₀
    let ops := fun v z => (op v z).map (rename signedSlot)
    let D₁ := fun v => sliceMatrix (ops v) words (out.map C) (input.map C)
    let term := fun v => sliceMatrix (ops v) words
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map C) (input.map C)
    ∀ (hclose : ∀ v i j, ‖τ v (σ v (endpoint i j)) - τ v (eval (x v)
      (MvPolynomial.map (σ v) (D₁ v.val i j)))‖ ≤ (2:ℝ)^(-30*P)*B)
    (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ cost v)
    (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hξ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (hp : (m n : ℝ) ≤ P) (hv : s.card ≤ m n ^ e) (hn : t*((0+1)*d)+1 ≤ m n ^ l)
    (hw : Fintype.card (SignedSlot I J S) ≤ w),
    let receiving := manyReceivingJet k Bₚ a₀ fp fa =
      pureCoordinates (2*k) (manyDirection S E)
    let L := SignedSlot I J S → Fin (t*((0+1)*d)+1)
    let A := fun ij : (Fin t → W₀ × Y₀) × (Fin t → Y₀) => pathTensor endpoint ij.1 ij.2
    let T := fun v (a : L) (ij : (Fin t → W₀ × Y₀) × (Fin t → Y₀)) =>
      pathTensor ((term v).map (eval (fun u => gridNode F (a u)))) ij.1 ij.2
    ∀ (model : Ideal (𝓞 F) → L → F → EuclideanSpace ℂ ((Fin t → W₀ × Y₀) × (Fin t → Y₀)))
      (size : Ideal (𝓞 F) → L → F → Prop)

      (_ : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧
        ‖rawVector z (T v i) - model v i z‖ ≤ discTraceError P (smoothR (m n)) b c g ∧ size v i z)
      (_ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M),
    let J₀ := (Fin t → W₀ × Y₀) × (Fin t → Y₀)
    ∀ {E₀ I₀ A₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
      (W : Submodule ℂ E₀) (Φ : E₀ →L[ℂ] ℂ) (Z : I₀ → E₀)
      (Y : J₀ → ℝ) (j : J₀) (hj : Y j = 1) (hy : 1 ≤ frob Y)
      (hm : 0 < (m n : ℝ)) (hq₀ : 0 < q)
      (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
        ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
          algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
      (value : (J₀ → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt Y value diam delta)
      (steps : Finset A₀) (price mass len : A₀ → ℝ) (C H γ ε sc data ideal δ : ℝ)
      (hstep : ∀ i ∈ steps, price i ≤ mass i * C + len i * H + len i * ε)
      (hsum : ∑ i ∈ steps, mass i = 1) (hlen : ∑ i ∈ steps, len i = 1 + 2 * γ)
      (hγ : 0 ≤ γ) (hdim : C + H ≤ sc + data + ε)
      (hgap : 1 ≤ sc - 2 * H) (hideal : (1 + γ) * sc + data - δ ≤ ideal)
      (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
      (overhead : ℝ) (hi : 0 ≤ ideal) (hd : 0 ≤ diam) (hd' : 0 ≤ delta)
      (hprec : (m n : ℝ) * (4 * (1 + t * ideal + diam * (Real.log (Fintype.card J₀) / Real.log 2))) ≤ q)
      (hY : value Y = t * ideal) (hgain : 2 + 4 * delta + 2 * overhead < t * γ)
      (htol : (2:ℝ) ^ (-((auxU u (m n):ℝ)^380)) ≤ Real.log 2 / (3 * (4 * (1 + (t * ideal + diam * (Real.log (Fintype.card J₀) / Real.log 2))))))
      (hinit : ‖traceVector Y - rawVector ξ A‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)))
      (build : ∀ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, size v i (lift v i)) →
        ∃ (support : J₀ → Finset ℤ) (coeff : J₀ → ℤ → ℤ),
        let rounded := fun i => dyadicTrunc (support i) (coeff i) (m n)
        ‖(∑ v ∈ s, ∑ i, model v i (lift v i)) - traceVector rounded‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)) ∧
        (W ⊓ LinearMap.ker Φ.toLinearMap < W →
          ∀ y : I₀ → E₀, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
          (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^((m n)^4))⁻¹) →
          Nonempty (ModelData J₀ rounded (value rounded) (t * ∑ i ∈ steps, price i) overhead))),
      Nonempty (Arithmetic W Φ Z (m n) receiving) := by
  filter_upwards [many_fixed_endpoint_close scale u e l w hu hb₀ hc₀ hg] with n close
  intro F I J S E Z₀ W₀ X₀ Y₀ _ _ _ _ N k Bₚ a₀ fp fa _ _ _ _ _ _ _ _ _ _ _ _ s R K _ _
    σ hσ ultra hr τ hτ hultra t shift n₀ deg₀ marks hbₚ endpoint op words out input x hx B P hb hP
    hdeg hlen₀ hsize d ops D₁ term hclose q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
  refine close k Bₚ a₀ fp fa s R K σ hσ ultra hr τ hτ hultra t d endpoint term x B P hb hP
    ?_ hsize ?_ q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
  · exact fun v => chosen_signed_slice_degree_map (σ v) k (op v.val) words out input (hdeg v) hlen₀
  · exact fun v => chosenSignedEntries k shift (σ v) (τ v) marks Bₚ a₀ fp fa hbₚ (x v) (hx v)
      (ops v.val) words out input endpoint _ (hclose v)

#print axioms chosen_signed_close
end Q484.JointCrystal
