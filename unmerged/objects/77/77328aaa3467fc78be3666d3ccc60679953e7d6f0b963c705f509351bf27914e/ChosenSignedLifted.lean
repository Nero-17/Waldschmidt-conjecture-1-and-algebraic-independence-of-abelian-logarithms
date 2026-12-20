import Q484.HeightFull.ChosenSignedCorrectedDegree
import Q484.HeightFull.ChosenSignedMatrix
import Q484.HeightFull.ChosenSignedPaired
import Q484.HeightFull.ChosenSignedSlicePair
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open NumberField MvPolynomial Filter Q484.Scales
open scoped NumberField Classical

open Q484.Signed.Direct Q484.HeightGrid Q484.Upper
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 3200000 in
theorem chosen_signed_lifted {m D : ℕ → ℕ} (scale : PaperScale m D)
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
    (raw : Z₀ → Matrix X₀ X₀ F)
    (right : Ideal (𝓞 F) → Matrix X₀ X₀ F)
    (lift : Ideal (𝓞 F) → Z₀ → Matrix X₀ X₀ F)
    (target : ↥s → Z₀ → Matrix X₀ X₀ E)
    (pol : Ideal (𝓞 F) → Z₀ → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W₀ → List Z₀) (out : Matrix Y₀ X₀ F) (input : Matrix X₀ Y₀ F)
    (x : ∀ v, SignedSlot I J S → K v) (hx : ∀ v, τ v ∘ x v = finalJetSignedPoint shift marks Bₚ a₀ fp fa)
    (M P : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P)
    ,
    let op : Ideal (𝓞 F) → Z₀ → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F) := fun v a => pol v a * (right v).map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift v a).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    ∀ (hdeg : ∀ v : ↥s, ∀ z i j, (pol v.val z i j).totalDegree ≤ deg₀)
    (hlen₀ : ∀ l, (words l).length ≤ n₀) (budget : M*((n₀:ℝ)+1) ≤ 10*P)
    (hraw : ∀ v z i j, ‖σ v (raw z i j)‖ ≤ (2:ℝ)^M)
    (hmain : ∀ v z i j, ‖target v z i j -
      eval₂Hom ((τ v).comp (σ v)) (finalJetSignedPoint shift marks Bₚ a₀ fp fa)
        (rename signedSlot (pol v.val z i j))‖ ≤ (2:ℝ)^(-40*P))
    (hlift : ∀ v z, let φ := (τ v).comp (σ v)
      let ev := (eval₂Hom φ (finalJetSignedPoint shift marks Bₚ a₀ fp fa)).comp
        (rename (signedSlot (I:=I) (J:=J) (S:=S))).toRingHom
      let err := (raw z).map φ - target v z + (pol v.val z).map ev * (1-(right v.val).map φ)
      ∀ i j, ‖err i j - φ (lift v.val z i j)‖ ≤ (2:ℝ)^(-40*P))
    (hout : ∀ v i j, ‖σ v (out i j)‖ ≤ (2:ℝ)^M)
    (hin : ∀ v i j, ‖σ v (input i j)‖ ≤ (2:ℝ)^M),
    let B := ((2:ℝ)^M)^(n₀+2 : ℕ)
    let endpoint := sliceMatrix raw words out input
    let d := 1+2*k+n₀*deg₀
    let ops := fun v z => (op v z).map (rename signedSlot)
    let term := fun v => sliceMatrix (ops v) words
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map (C : F →+* MvPolynomial (SignedSlot I J S) F)) (input.map (C : F →+* MvPolynomial (SignedSlot I J S) F))
    ∀ (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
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
  filter_upwards [chosen_signed_paired scale u e l w hu hb₀ hc₀ hg] with n close
  intro F I J S E Z₀ W₀ X₀ Y₀ _ _ _ _ N k Bₚ a₀ fp fa _ _ _ _ _ _ _ _ _ _ _ _ s R K _ _
    σ hσ ultra hr τ hτ hultra t shift n₀ deg₀ marks hbₚ raw right lift target pol words out input x hx M P hM hP op
    hdeg hlen₀ budget hraw hmain hlift hout hin B endpoint d ops term q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
  refine close k Bₚ a₀ fp fa s R K σ hσ ultra hr τ hτ hultra t shift n₀ deg₀ marks hbₚ
    raw op words out input x hx M P hM hP
    (fun v z => chosen_signed_corrected_degree (pol v.val z) (right v.val) (lift v.val z) (hdeg v z))
    hlen₀ budget ?_ hout hin
    q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
  intro v z
  exact signed_pair_matrix (σ v) (τ v) (hτ v) (ultra v) hultra signedSlot (x v) _ (hx v)
    (raw z) (lift v.val z) (right v.val) (target v z) (pol v.val z) M P P 1 hM hP (hraw v z)
    (by simp) (fun i j => by simpa only [mul_one] using hmain v z i j) (hlift v z)
#print axioms chosen_signed_lifted
end Q484.JointCrystal
