import Q484.JointCrystal.Entry75JinActualRows
import Q484.JointCrystal.Entry75JinDirection
import Q484.JointCrystal.Entry75JinCost
namespace Q484.HeightGrid
open Q484.Katz
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.JointCrystal Q484.CrystalFull
theorem entry75JinEvaluated {F I : Type} [Group I] {m₀ : ℕ} [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 2 ≤ R) (c s₀ : ℕ) (hc : (s₀:ℝ) ≤ R^64) (costU recv arch : ℝ)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀)
    {Atom Term : Type}
    (support : BoundedFrequency d m₀ → (Fin d → ℕ) → Finset Term)
    (coeff : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → F)
    (words : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → List Atom)
    (pure : I → Atom → F)
    (approx : I → Atom → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (hv : 0 ≤ recvHeight) (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M) :
    let a := fun u y k => entry77Expand (support u k) (coeff u k) (words u k) (pure y)
    let poly := fun u y k => entry77Expand (support u k) (C ∘ coeff u k) (words u k) (approx y)
    jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch →
    jetRowCosts q place J (fun u y k m => (poly u y k).coeff m) R s₀ polyCost polyRecv polyArch →
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ {A : Type} [Field A] [CharZero A] (incl : ∀ v : W, A →+* K v) (z : MarkParam I₀ J₀ → A) (shift : W → Equiv.Perm I)
      (except : W → (BoundedFrequency d m₀) → Finset I),
    let x := fun v => incl v ∘ z
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    ∀ (δ : ℝ), 0 ≤ δ → (2:ℝ)^recvHeight * δ ≤ (2:ℝ)^(-40*P) →
    (∀ v u k, (∑ i, k i) ≤ J → ∀ t ∈ support u k, ‖σ v (coeff u k t)‖ ≤ (2:ℝ)^recvHeight) →
    (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (σ v (pure y w))
      (eval (x v) (MvPolynomial.map (σ v) (approx (shift v y) w)))) →
    ∀ {D : ℕ}, (∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D) →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → (BoundedFrequency d m₀) → Matrix Y Y F,
    let repl : W → (BoundedFrequency d m₀) → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β))) (J₁ : ℕ)
    (χ : (Fin (r) × β) → I → I →* Fˣ) (ζ : F) (phase : (Fin (r) × β) → I → Fin d → ZMod N)
    {ι κ : Type} (ix : Fin d ≃ Q484.Crystal.Col ι κ)
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (slots : Option (Col ι κ) → MarkParam I₀ J₀)
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → A) (B₀ : Matrix (Fin 2) (Fin 2) A)
    (c₁ c₂ : Cross ι κ A) {width : ℕ} (y₀ : Node ι κ width)
    (hb : B₀.det = 1) (hz : ∀ j, z (slots j) = jinDirectionPoint p mp B₀ c₁ c₂ y₀ j)
    (hrd : r = 2 * degreeBound p),
    let dataW := jinDirectionData ix slots r F
    let receiving := receivingJet p mp B₀ c₁ c₂ y₀ = pureCoordinates (2 * degreeBound p) (jetDirection ι κ A)
    ∀
    (Z : SingleAlphabet (Fin (r) × β) d m₀ → Matrix (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (r) × β → I)) × (Fin (r) × β → JetIndex d J))) (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (r) × β → I)) × (Fin (r) × β → JetIndex d J))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m₀ J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight χ phase full J₁ J (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.jetDirection ι κ F ∘ ix) v)) ζ labels m₀) l)

    (hM : ((Fintype.card (Fin (r) × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (r) × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)) {archR : ℝ}
    (hR : (1 + Fintype.card ↥(allSelections (Fin r) (β × Fin d)) *
      (Fintype.card (↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ) ⊕ (Fin r → β)) : ℝ) *
      (1 + J : ℝ)^Fintype.card (Fin r × β)) ^ (J₁ + full.card * (m₀-1)) ≤ (2:ℝ)^archR),
    (∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ costU +
        Real.log ((Fintype.card (Fin r × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ∧
      (∀ s i j, IdealClears D (Z s i j)) ∧
      ∀ s (τ : F →+* ℂ) i j, ‖τ (Z s i j)‖ ≤ (2:ℝ)^(max (max arch archR) 0)) ∧
    let cost := costU + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card (MarkParam I₀ J₀) * (archT + archLift))
    let T := J₁ + full.card * (m₀-1)
    let n := Fintype.card (Fin (r) × β → I) * (dataW.denominator)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m₀ J₁ J (fun _ => repl w)
      dataW.coeff χ ζ phase
    let deg := max D ((J₁ + full.card*(m₀-1))*dataW.degree)
    let b : ℝ := max 1 (dataW.mass * ((deg+1:ℕ):ℝ)^dataW.degree)
    let right := (1 + Fintype.card ↥(allSelections (Fin (r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β)) : ℝ) *
          b * (1 + J : ℝ)^Fintype.card (Fin (r) × β)) ^ (J₁ + full.card * (m₀-1))
    let Y := Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (r) × β → I)) × (Fin (r) × β → JetIndex d J))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (dataW.denominator : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I₀ J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)) ∧
    (∀ w l i j, ‖σ w (Z l i j)‖ ≤ (2:ℝ)^M) ∧
    (receiving → ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (letters w l i j)))) := by
  intro a poly data pdata W Y K σ raw A _ _ incl z shift except x op mask e m deleted hbad δ hd price hc₀ cut
  intro D hp archT costT
  obtain ⟨T,hT,rest⟩ := entry75JinActualRows q place recvHeight fw R hr c s₀ hc costU recv arch
    row col support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM hsize hbc
    data pdata incl z shift except deleted hbad δ hd price hc₀ cut hp
  refine ⟨T,hT,?_⟩
  intro corr archU archLift costLift
  obtain ⟨U,lift,hu,hl,harch,henv,E,letters⟩ := rest
  refine ⟨U,lift,?_⟩
  intro repl family
  refine ⟨hu,hl,harch,henv,E,?_⟩
  intro r N _ β _ _ labels _ _ full J₁ χ ζ phase ι κ ix _ _ slots p mp B₀ c₁ c₂ width y₀ hb hz hrd
  subst r
  intro dataW receiving Z hZ hM' small hroot hden hχ archR hR
  refine ⟨entry75JinLetterCost labels full m₀ J₁ J χ ζ phase ix raw U Z hZ hχ hroot henv harch hR,?_⟩
  exact letters labels full J₁ χ ζ phase ix dataW receiving
    (entry75JinDirection ix slots p mp B₀ c₁ c₂ y₀ hb σ incl z hz) Z hZ hM' hroot hden hχ
#print axioms entry75JinEvaluated
end Q484.HeightGrid
