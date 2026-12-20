import Q484.HeightFull.ChosenDirectTwoCosts
import Q484.SignedFull.DirectTrimMass
import Q484.HeightFull.ChosenIdealOdd
import Q484.HeightFull.ChosenOddJetCosts
import Q484.HeightFull.ChosenDirectPriced
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosen_direct_measured {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 2 ≤ R) (c s₀ : ℕ) (hc : (s₀:ℝ) ≤ R^64) (costU recv arch : ℝ)
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts q place J (fun u y k m => (poly u y k).coeff m) R s₀ polyCost polyRecv polyArch)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ (x : ∀ v : W, MarkParam I₀ J₀ → K v) (shift : W → Equiv.Perm I)
      (except : W → S → Finset I),
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ {D : ℕ}, (∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D) →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (repl v u i j).totalDegree ≤ D) ∧
    (∀ v (τ : F →ₐ[ℚ] ℂ) u i, ∑ j, nodeMass τ 1 (repl v u i j) ≤
        (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card (MarkParam I₀ J₀) * (archT + archLift))) ∧
    (∃ E : Ideal (𝓞 F), E ≠ ⊥ ∧ normalizedLogNorm E ≤ costU + (costT + costLift + Real.log 2) ∧
      (∀ v u i j, gridIdealClear E (repl v u i j)) ∧
      (∀ u i j, IdealClears E ((raw u * U) i j))) ∧
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    (∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) ((repl v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F]
      (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits K σ x
        repl (fun u => raw u * U) 1
        (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P := by
  intro W Y K σ raw x shift except op mask e m deleted hbad ht 
    hraw D hp archT costT
  obtain ⟨T,hT,rest⟩ := chosen_direct_two_costs q place recvHeight fw R hr c s₀ hc costU recv arch a data
    row col poly polyCost polyRecv polyArch pdata hv P M hP hM hsize hbc x shift except deleted hbad ht hraw
  refine ⟨T,hT,?_⟩
  intro corr archU archLift costLift
  obtain ⟨U,lift,rest⟩ := rest
  refine ⟨U,lift,?_⟩
  intro repl family
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,other⟩ := rest
  have hd : ∀ v u i j, (repl v u i j).totalDegree ≤ D :=
    direct_repl_degree poly shift except T lift hp
  refine ⟨hd,?_,?_,h1,h2,h3,h4,h5,h6,h7,h8,other⟩
  · intro v τ u i
    refine (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ => ((D:ℝ)+1)^Fintype.card (MarkParam I₀ J₀) * (archT + archLift)) ?_).trans (by simp)
    intro j _
    have hs : ((repl v u i j).support.card:ℝ) ≤ ((D:ℝ)+1)^Fintype.card (MarkParam I₀ J₀) := by
      exact_mod_cast Q484.Quant.supportCardBound _ (hd v u i j)
    unfold nodeMass
    simp only [Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
    refine (Finset.sum_le_sum (g := fun _ => archT + archLift) (fun m _ => h6 v τ.toRingHom u i j m)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs ((norm_nonneg _).trans (h6 v τ.toRingHom u i j 0))
  · obtain ⟨E,he,hn,clear⟩ := jointEnvelope.ideal h8
    exact ⟨E,he,hn,fun v u i j m => clear _ (.inr ⟨v,u,i,j,m,rfl⟩),
      fun u i j => clear _ (.inl ⟨u,i,j,rfl⟩)⟩
#print axioms chosen_direct_measured
end Q484.HeightGrid
