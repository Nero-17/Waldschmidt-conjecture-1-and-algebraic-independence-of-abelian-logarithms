import Q484.SingleCrystal.ManyPairAtlasLiftOne
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem manyPairAtlasLiftIf {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (receiving : Prop) (R : ℝ) (hr : 0 < R)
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
    (receiving → ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      localPair ((2:ℝ)^recvHeight) ((2:ℝ)^(-40*P)) (σ v (a u y j))
        (eval (x v) (MvPolynomial.map (σ v) (poly v u (shift v y) j)))) →
    (∀ v u i j, ‖σ v ((raw u) i j)‖ ≤ (2:ℝ)^M) →
    ∀ T : Matrix Y Y F, ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)) →
    recvHeight ≤ M →
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ archLift) ∧
    (receiving → jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t) costLift) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (0:ℝ) + 2 * (0:ℝ))) ∧
    (receiving → ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u) i j))
      (eval (x v) (MvPolynomial.map (σ v) (repl v u i j)))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad hpair hL T hrT hm
  intro corr archLift costLift
  by_cases h : receiving
  · obtain ⟨lift, hd, ha, he, hl, hp⟩ :=
      manyPairAtlasLiftOne (J:=J) q place recvHeight fw R hr a poly hv P M hP hM x shift except
        deleted hbad (hpair h) hL T hrT hm
    refine ⟨lift,?_⟩
    intro repl
    exact ⟨hd,ha,fun _ => he,hl,fun _ => hp⟩
  · refine ⟨fun _ _ => 0, ?_⟩
    intro repl
    refine ⟨?_, ?_, fun hh => (h hh).elim, ?_, fun hh => (h hh).elim⟩
    · intro v u i j
      exact ⟨0,by simp⟩
    · intro v u i j τ
      simp only [Matrix.zero_apply, map_zero, norm_zero]
      unfold archLift
      positivity
    · intro v u
      simp only [Matrix.rank_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero]
      positivity
#print axioms manyPairAtlasLiftIf
end Q484.HeightGrid
