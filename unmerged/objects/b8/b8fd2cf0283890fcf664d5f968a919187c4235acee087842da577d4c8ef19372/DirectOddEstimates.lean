import Q484.HeightFull.ChosenOddGeometry
import Q484.SignedFull.DirectTrimMass
import Q484.HeightFull.ChosenIdealOdd
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion NumberField IsDedekindDomain
open scoped Fin.CommRing NumberField
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
theorem chosen_odd_estimates {I V F W S : Type} [Field F] [NumberField F] [Fintype V]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (except : W → S → Finset I)
    (B₁ : ℕ) (Hbudget₁ aMax₁ R Hbudget A aMax M P : ℝ)
    {D : ℕ} (hp : ∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D)
    (chosen : ChosenOddResult J K σ row col scale idx x shift poly a sample q B c deleted except B₁
      Hbudget₁ aMax₁ R Hbudget A aMax M P) :
    let Y := JetIndex d J × I
    let raw := fun u => productJet J (a u)
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^aMax₁ + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax₁ * ((sample.card:ℝ)+1)^c + 1))
    let costT := (2*(B₁:ℝ) + Hbudget₁ + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))
    let costU := (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    let letters := fun v u => (repl v u).map (chartSubstitution row col scale idx)
    (∀ v u i j, (letters v u i j).totalDegree ≤ D*2) ∧
    (∀ v (τ : F →ₐ[ℚ] ℂ) u i,
      ∑ j, nodeMass τ 1 (letters v u i j) ≤
        (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card V * (archT + archLift) *
          (max 1 (3*(scale:ℝ)))^D)) ∧
    (∃ E : Ideal (𝓞 F), E ≠ ⊥ ∧ normalizedLogNorm E ≤ costU + (costT + costLift + Real.log 2) ∧
      (∀ v u i j, gridIdealClear E (letters v u i j)) ∧
      (∀ u i j, IdealClears E ((raw u * U) i j))) ∧
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (4 * (c:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    (∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F]
      (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits K σ x
        (fun v u => (repl v u).map (chartSubstitution row col scale idx)) (fun u => raw u * U) 1
        (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P := by
  intro Y raw op mask e m archT costT
  obtain ⟨T,hT,rest⟩ := chosen
  refine ⟨T,hT,?_⟩
  intro corr archU costU archLift costLift
  obtain ⟨U,lift,rest⟩ := rest
  refine ⟨U,lift,?_⟩
  intro repl family letters
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,other⟩ := rest
  exact ⟨direct_trim_degree row col scale idx poly shift except T lift hp,
    direct_trim_mass row col scale idx poly shift except T lift hp h6,
    chosen_ideal_odd row col scale idx raw U repl h8, h1,h2,h3,h4,h5,h6,h7,h8,other⟩
#print axioms chosen_odd_estimates
end Q484.ReceivingFull
