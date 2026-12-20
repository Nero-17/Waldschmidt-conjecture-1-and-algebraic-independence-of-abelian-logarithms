import Q484.SignedFull.ActualTailTrimGeometry
import Q484.SignedFull.ActualTailTrimArch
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
def ActualTailTrimWith {I V F W S : Type} [Field F] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (R Hbudget A aMax M P : ℝ)
    (extra : Matrix (JetIndex d J × I) (JetIndex d J × I) F →
      (W → Matrix (JetIndex d J × I) (JetIndex d J × I) F) →
      (W → S → Matrix (JetIndex d J × I) (JetIndex d J × I) F) → Prop) : Prop :=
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
      extra U corr lift ∧
      ∀ v u i j,
        let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
        localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j))))

theorem actual_tail_trim_with {I V F W S : Type} [Field F] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (R Hbudget A aMax M P : ℝ)
    (extra : Matrix (JetIndex d J × I) (JetIndex d J × I) F →
      (W → Matrix (JetIndex d J × I) (JetIndex d J × I) F) →
      (W → S → Matrix (JetIndex d J × I) (JetIndex d J × I) F) → Prop) :
    let Y := JetIndex d J × I
    let raw := fun u => productJet J (a u)
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    (∀ (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F),
      (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) →
      (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank) →
      (∀ v u i j,
        let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
        localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j))))) →
      extra U corr lift) →
    ActualTailTrimResult J K σ row col scale idx x shift poly a sample q B c deleted R Hbudget A aMax M P →
    ActualTailTrimWith J K σ row col scale idx x shift poly a sample q B c deleted R Hbudget A aMax M P extra := by
  intro Y raw op e build result
  obtain ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,pair⟩ := result
  exact ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,
    build U _ lift den rank pair,pair⟩

#print axioms actual_tail_trim_with
end Q484.ReceivingFull
