import SingleTowerApprox44Masked

namespace Q484.HeightGrid
open scoped Classical
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {I J V X F Ξ W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))

theorem singleTowerSelectedReceiver33 {B G L Z : Type} [Fintype B] [Fintype G] [DecidableEq (B × G)] [Nonempty (B × G)] (p : ℕ) [Fact p.Prime] (K : W → Type)
    [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (σ v)) (fw : complexBallApproximation F)
    (op : W → (L × Z) → Matrix (B × G) (B × G) (MvPolynomial V F))
    (A : (L × Z) → Matrix (B × G) (B × G) F) (R : Matrix (B × G) (B × G) F) (T : W → Matrix (B × G) (B × G) F)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P)
    {r : ℝ} (hr : 8 ≤ r) (chart : Finset G)
    (valid : W → G → Prop)
    (recv : ∀ v, ∃ exc : Finset G, chart ⊆ exc ∧
      exc.card * ⌊r⌋₊^40 ≤ Fintype.card G ∧ ∀ y ∉ exc, valid v y)
    (c s : ℕ)
    (hu : ((1-R).rank : ℝ)*r^31 ≤ (Fintype.card (B × G) : ℝ)*(2*(c:ℝ)))
    (ht : ∀ v, ((1-T v).rank : ℝ)*r^31 ≤ (Fintype.card (B × G) : ℝ)*(2*(s:ℝ)))
    (hL : ∀ v z i j, ‖σ v ((A z * R) i j)‖ ≤ (2:ℝ)^H)
    (paid : W → Finset G → (L → Z → Matrix (B × G) (B × G) F) → Prop)
    (fixed33 : ∀ v, ∀ exc : Finset G, exc.card * ⌊r⌋₊^40 ≤ Fintype.card G →
        ∀ lift : L → Z → Matrix (B × G) (B × G) F,
        (∀ l z, ((lift l z).rank : ℝ)*r^31 ≤
          ((Fintype.card B * (Fintype.card G / ⌊r⌋₊^40) : ℕ) : ℝ)*r^31 +
          (Fintype.card (B × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ))) → paid v exc lift) :
    let D := fun v z => (op v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v z (i j : B × G), i.2 ∉ chart → valid v i.2 → ‖(A z).map (σ v) i j - D v z i j‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v z i j, ‖(D v z * (T v).map (σ v)) i j‖ ≤ (2:ℝ)^H) →
    ∃ except : W → Finset G, (∀ v, chart ⊆ except v) ∧
      (∀ v, (except v).card * ⌊r⌋₊^40 ≤ Fintype.card G) ∧
    let Dstar := fun v z => Matrix.of fun (i j : B × G) => if i.2 ∈ except v then D v z i j else (A z).map (σ v) i j
    let E := fun v z => (A z * R).map (σ v) - Dstar v z + D v z * (1 - (T v).map (σ v))
    ∃ lift : W → (L × Z) → Matrix (B × G) (B × G) F,
      (∀ v, paid v (except v) (fun l z => lift v (l,z))) ∧
      jointEnvelope (K := F) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card (B × G) : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (E v z).rank ∧
        ((lift v z).rank : ℝ)*r^31 ≤
          ((Fintype.card B * (Fintype.card G / ⌊r⌋₊^40) : ℕ) : ℝ)*r^31 +
          (Fintype.card (B × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ))) ∧
      (∀ v z i j, ‖E v z i j - σ v (lift v z i j)‖ ≤ (2:ℝ)^(-40*P)) ∧
      ∀ v z i j,
        let raw := op v z * (T v).map (C : F →+* MvPolynomial V F) + (lift v z).map C
        localPair ((2:ℝ)^H) ((2:ℝ)^(-40*P)) (σ v ((A z * R) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (raw i j)))) := by
  classical
  intro D e m hrow hbound
  choose except sub count good using recv
  refine ⟨except, sub, count, ?_⟩
  obtain ⟨lift, envelope, ranks, error, pair⟩ :=
    singleTowerApprox44Masked row col scale idx p K σ x prime compat dense fw op A R
      T H P hH hP hr except count c s hu ht hL
      (fun v z i j hi => hrow v z i j (fun h => hi (sub v h)) (good v _ hi)) hbound
  exact ⟨lift, (fun v => fixed33 v (except v) (count v) (fun l z => lift v (l,z)) (fun l z => (ranks v (l,z)).2)), envelope, ranks, error, pair⟩

#print axioms singleTowerSelectedReceiver33
end Q484.HeightGrid

