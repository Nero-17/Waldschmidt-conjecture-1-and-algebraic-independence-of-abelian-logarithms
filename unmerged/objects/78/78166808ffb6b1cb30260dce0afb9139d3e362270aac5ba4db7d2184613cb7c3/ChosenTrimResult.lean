import Q484.HeightFull.ChosenActualLetters
import Q484.SignedFull.ActualTailTrimGeometry
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion NumberField IsDedekindDomain
open scoped Fin.CommRing NumberField
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
theorem chosen_trim_result {I V F W S : Type} [Field F] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (R Hbudget A aMax M P : ℝ)
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [∀ v, IsUltrametricDist (K v)]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (h : ActualTailTrimResult J K σ row col scale idx x shift poly a sample q B c deleted R Hbudget A aMax M P) :
    let Y := JetIndex d J × I
    let raw := fun u => productJet J (a u)
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let D := fun v u => (op v u).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∃ T : Matrix Y Y F,
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    jointEnvelope (fun z => ∃ u i j m, ((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m = z)
      ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
    ∃ U : Matrix Y Y F, ∃ Z : ∀ v, S → Matrix Y Y (K v),
      (∀ v u, ((raw u).map (σ v) - Z v u).rank ≤ deleted) ∧
      (∀ v u i j, ‖σ v ((raw u * U) i j)‖ ≤ (2:ℝ)^M) ∧
      (∀ v u i j, ‖Z v u i j - D v u i j‖ ≤ (2:ℝ)^(-40*P)) ∧
      (∀ v u i j, ‖(D v u * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^M) ∧
      ∃ lift : W → S → Matrix Y Y F,
      (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))) ∧
      (∀ (τ : F →+* ℂ) u i j m₀,
        ‖τ (((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))) ∧
      (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ (Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2) ∧
      (∀ v (τ : F →+* ℂ) u i j m₀,
        ‖τ (((op v u * (corr v).map (C : F →+* MvPolynomial V F) +
          (lift v u).map C : Matrix Y Y (MvPolynomial V F)) i j).coeff m₀)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) +
        (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2) ∧
      (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
      jointEnvelope (K := F) (fun z => ∃ v u i j d,
        ((op v u * (corr v).map (C : F →+* MvPolynomial V F) +
          (lift v u).map C : Matrix Y Y (MvPolynomial V F)) i j).coeff d = z)
        (((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) +
         (2 * (e:ℝ) * Real.log q + Real.log (max 1 ((Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2))) + Real.log 2) ∧
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z)
        ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
      jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t)
        (2 * (e:ℝ) * Real.log q + Real.log (max 1 ((Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2))) ∧
      (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank) ∧
      (∀ v u i j,
        let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
        localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j))))) ∧
      Q484.Signed.Direct.TrimmedSample (Base := Base) row col r marks H₀ N radius digits K σ x
        (fun v u => (op v u * (corr v).map (C : F →+* MvPolynomial V F) +
          (lift v u).map C).map (chartSubstitution row col scale idx))
        (fun u => raw u * U) 1 (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F))
        (fun _ _ => 0) 0 1 1 M P := by
  intro Y raw op D e m
  unfold ActualTailTrimResult at h
  obtain ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,pair⟩ := h
  refine ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,pair,?_⟩
  exact Q484.Signed.Direct.chosen_actual_letters (Base:=Base) row col r marks H₀ N radius digits K σ x _ _ M P hM hP pair
#print axioms chosen_trim_result
end Q484.ReceivingFull
