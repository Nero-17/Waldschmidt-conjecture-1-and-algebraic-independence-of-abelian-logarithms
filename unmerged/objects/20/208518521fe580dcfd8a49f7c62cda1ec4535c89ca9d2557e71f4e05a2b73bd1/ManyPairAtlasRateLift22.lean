import Q484.SingleCrystal.ManyPairAtlasLiftCorrected22
import Q484.PositiveSection.LetterRates
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem manyPairAtlasRateLift22 {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 0 ≤ R) (c : ℕ) {rightCost : ℕ}
    (a : S → I → (Fin d → ℕ) → F)
    {V : Type} [Nonempty (JetIndex d J)]
    (poly : ↥(primesOverFinset place (𝓞 F)) → S → I → (Fin d → ℕ) → MvPolynomial V F)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ (x : ∀ v : W, V → K v) (shift : W → Equiv.Perm I)
      (except : W → S → Finset I),
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly v u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      localPair ((2:ℝ)^recvHeight) ((2:ℝ)^(-40*P)) (σ v (a u y j))
        (eval (x v) (MvPolynomial.map (σ v) (poly v u (shift v y) j)))) →
    ∀ U : Matrix Y Y F, ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)) →
    (∀ v u i j, ‖σ v ((raw u * U) i j)‖ ≤ (2:ℝ)^M) →
    ∀ T : Matrix Y Y F, ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(rightCost:ℝ)) →
    ∀ {Ξ : Type} (Z : Ξ → Matrix Y Y F) {weight : ℝ},
    Q484.PositiveSection.letterRates q place weight
      (fun i : Option Ξ => Option.elim i 1 Z * T) →
    recvHeight + weight ≤ M →
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ archLift) ∧
    jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t) costLift ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (rightCost:ℝ))) ∧
    ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (repl v u i j))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad hpair U hrU hL T hrT Ξ Z weight rate budget
  have hT : ∀ v i j, ‖σ v (T i j)‖ ≤ (2:ℝ)^weight := by
    intro v i j
    have h := rate.1 v none i j
    simp only [Option.elim_none, Matrix.one_mul] at h
    exact h
  have hbc : (2:ℝ)^recvHeight * (2:ℝ)^weight ≤ (2:ℝ)^M := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) budget
  exact manyPairAtlasLiftCorrected22 (J:=J) (rightCost:=rightCost)
    q place recvHeight fw R hr c a poly hv P M hP hM x shift except deleted hbad hpair
    U hrU hL T hrT ((2:ℝ)^weight) (by positivity) hbc hT

#print axioms manyPairAtlasRateLift22
end Q484.HeightGrid
