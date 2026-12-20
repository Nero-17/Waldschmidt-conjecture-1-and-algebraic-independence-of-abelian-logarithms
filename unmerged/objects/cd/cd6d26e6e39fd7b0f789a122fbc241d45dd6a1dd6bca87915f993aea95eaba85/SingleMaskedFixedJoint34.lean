import Q484.SignedFull.SingleMaskedGroup23
namespace Q484.HeightGrid
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
section
variable {d N₀ : ℕ} [NeZero N₀]
local notation "I" => Multiplicative (Fin d → ZMod N₀)
local instance : AddCommGroup I := singleMaskedAdd23 d N₀

theorem singleMaskedFixedJoint34 {F : Type} {m₀ r : ℕ} {β : Type} [Fintype β] [DecidableEq β] [Field F] [NumberField F]
    {J : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 2 ≤ R) (c s₀ : ℕ) (hc : (s₀:ℝ) ≤ R^64) (costU recv arch : ℝ)
    (a : (Fin (2*r) × β) × BoundedFrequency d m₀ → I → (Fin d → ℕ) → F)
    (ok : I → Prop) [DecidablePred ok] (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀)
    (poly : (Fin (2*r) × β) × BoundedFrequency d m₀ → I → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts q place J (fun u y k m => (poly u y k).coeff m) R s₀ polyCost polyRecv polyArch)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (fun y k => if ok y then a u y k else 0)
    ∀ {A : Type} [Field A] [CharZero A] (incl : ∀ v : W, A →+* K v) (z : MarkParam I₀ J₀ → A) (shift : W → Equiv.Perm I)
      (exc : W → Finset I),
    let except := fun (v : W) (_ : (Fin (2*r) × β) × BoundedFrequency d m₀) => exc v
    let x := fun v => incl v ∘ z
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let deleted := Fintype.card (JetIndex d J) * (Fintype.card I / ⌊R⌋₊^40)
    (∀ v u y, y ∉ except v u → ok y) →
    (∀ v, (exc v).card * ⌊R⌋₊^40 ≤ Fintype.card I) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ {D : ℕ}, (∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D) →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∀ (models : W → Finset I → Equiv.Perm I → Matrix Y Y F → ((Fin (2*r) × β) → BoundedFrequency d m₀ → Matrix Y Y F) → Prop),
    (∀ (v : W) (count : (exc v).card * ⌊R⌋₊^40 ≤ Fintype.card I) (T : Matrix Y Y F), ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) →
      ∀ lift : (Fin (2*r) × β) → BoundedFrequency d m₀ → Matrix Y Y F,
      (∀ b u, ((lift b u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) → models v (exc v) (shift v) T lift) →
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → (Fin (2*r) × β) × BoundedFrequency d m₀ → Matrix Y Y F,
    let repl : W → (Fin (2*r) × β) × BoundedFrequency d m₀ → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v, models v (exc v) (shift v) T (fun b u => lift v (b,u))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀ {N : ℕ} [NeZero N]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → I → I →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → I → Fin d → ZMod N)
    (ix : Fin d → Col I₀ J₀) (f : MvPolynomial (MarkIndex I₀ J₀) ℚ) (anchor : MarkIndex I₀ J₀ → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m₀ → Matrix (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))) (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m₀ J₁) (Subtype labels) (fun b u => raw (b,u) * U)
      (jetRight χ phase full J₁ J (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I₀ J₀ F) (ix ∘ v))) ζ labels m₀) l)
    (hf : aeval (projectMarks z) f = 0)
    (hM : ((Fintype.card (Fin (2*r) × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)),
    let cost := costU + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card (MarkParam I₀ J₀) * (archT + archLift))
    let T := J₁ + full.card * (m₀-1)
    let n := Fintype.card (Fin (2*r) × β → I) * (gridDenominator row col r f anchor)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m₀ J₁ J (fun b u => repl w (b,u))
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D ((J₁ + full.card*(m₀-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I₀ J₀ r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let b := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m₀-1))
    let Y := Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I₀ J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (letters w l i j))) := by

  intro W Y K σ raw A _ _ incl z shift exc except x op mask e m deleted good small ht hraw D hp
  intro archT costT models build
  exact singleMaskedGroup23 (d:=d) (N₀:=N₀) (r:=r) (β:=β) q place recvHeight fw R hr c s₀ hc costU recv arch
    a ok data row col poly polyCost polyRecv polyArch pdata hv P M hP hM hsize hbc
    incl z shift except good (fun v _ => small v) ht hraw hp
    (fun T lift => ∀ v, models v (exc v) (shift v) T (fun b u => lift v (b,u)))
    (fun T lift hT hl v => build v (small v) T hT (fun b u => lift v (b,u)) (fun b u => hl v (b,u)))
#print axioms singleMaskedFixedJoint34
end
end Q484.HeightGrid


