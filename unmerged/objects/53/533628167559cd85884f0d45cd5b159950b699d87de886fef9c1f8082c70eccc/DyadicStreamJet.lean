import Q484.SingleCrystal.DyadicStreamBlock
import Q484.SignedFull.DirectPsiRowStream
namespace Q484.Signed.Direct
open Q484.HeightGrid
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem psiRowStreamBlock {F : Type} {m₀ : ℕ} [Field F] [NumberField F]
    {d J N₀ : ℕ} [NeZero N₀]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 2 ≤ R) (m₁ b₀ a₀ c cut : ℕ) (hm : 1 ≤ m₁)
    (P : ℝ) (hP : 0 ≤ P)
    (a₁ : BoundedFrequency d m₀ → (Fin d → ZMod N₀) → (Fin d → ℕ) → F)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀)
    (poly₁ : BoundedFrequency d m₀ → (Fin d → ZMod N₀) → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F) :
    let costU := (m₁:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    ∀ (data : jetRowCosts q place J (fun u y k (_ : Unit) => a₁ u y k) R c costU costU costU)
      (pdata : jetRowCosts q place J (fun u y k m => (poly₁ u y k).coeff m) R 0 polyCost polyCost polyCost)
      (hd : ∀ u y k, (∑ t, k t) ≤ J → (poly₁ u y k).totalDegree ≤ cut+J),
    let recvHeight := (m₁:ℝ)*R^(b₀+200)
    let M := (m₁:ℝ)*R^(b₀+a₀+271)
    let I := Multiplicative (Fin d → ZMod N₀)
    let a := fun u (y : Multiplicative (Fin d → ZMod N₀)) => a₁ u y.toAdd
    let poly := fun u (y : Multiplicative (Fin d → ZMod N₀)) => poly₁ u y.toAdd
    let D := cut + J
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
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    let archT := (2:ℝ)^polyCost
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (0:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^costU
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → (BoundedFrequency d m₀) → Matrix Y Y F,
    let repl : W → (BoundedFrequency d m₀) → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → I → I →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → I → Fin d → ZMod N)
    (ix : Fin d ≃ Col I₀ J₀) (f : MvPolynomial (MarkIndex I₀ J₀) ℚ) (anchor : MarkIndex I₀ J₀ → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m₀ → Matrix (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))) (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m₀ J₁) (Subtype labels) (fun _ u => raw u * U)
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
    let letters := fun w => modelReplacement labels full m₀ J₁ J (fun _ => repl w)
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D ((J₁ + full.card*(m₀-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I₀ J₀ r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let b := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m₀-1))
    let Y := Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (2*r) × β → I)) × (Fin (2*r) × β → JetIndex d J))

    let mass := Fintype.card Y * (gridMassFactor (MarkParam I₀ J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)
    ∀ {Ξ : Type} (k : ℕ) (prec : ℝ) (slack : M*k ≤ 40*(P-prec))
      (expand : Ξ → List (SingleAlphabet (Fin (2*r) × β) d m₀))
      (hl : ∀ a, (expand a).length ≤ k)
      (R' : Ξ → Matrix Y Y F) (hR : ∀ a, R' a = ((expand a).map Z).prod),
    let Q := fun w a => ((expand a).map (letters w)).prod
    den^k ≠ ⊥ ∧ normalizedLogNorm (den^k) ≤ k*(cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ))) ∧
    (∀ w l i j, (Q w l i j).totalDegree ≤ k*deg) ∧
    (∀ w l i j, gridIdealClear (den^k) (Q w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (Q w l i j) ≤ (max 1 mass)^k) ∧
    ∀ w l i j, localPair ((2:ℝ)^(M*(k+1))) ((2:ℝ)^(-40*prec)) (σ w (R' l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (Q w l i j))) := by
  intro costU polyCost data pdata hd recvHeight M I a poly D W Y K σ raw A _ _ incl z shift except x op mask e m deleted hbad ht hraw archT costT
  refine Exists.imp (fun T h => ?_) (psiRowStream q place fw R hr m₁ b₀ a₀ c cut hm P hP a₁ row col poly₁ data pdata hd incl z shift except deleted hbad ht hraw)
  refine And.imp_right (fun h => ?_) h
  intro corr archU archLift costLift
  refine Exists.imp (fun U h => ?_) h
  refine Exists.imp (fun lift h => ?_) h
  intro repl family
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine Exists.imp (fun E h => ?_) h
  intro r N _ β _ _ labels _ _ full J₁ χ ζ phase ix f anchor Z hZ hf hM small hroot hden hχ
  intro cost B T' n den letters deg C₀ b right Y' mass Ξ k prec slack expand hl R' hR
  obtain ⟨hne,hcost,hdeg,hc,ha,hp⟩ := h labels full J₁ χ ζ phase ix f anchor Z hZ hf hM hroot hden hχ
  have hm' : 0 ≤ M := by unfold M; positivity
  exact Q484.SingleCrystal.streamBlock letters Z hne hcost hdeg hc ha σ x hp hm' slack expand hl R' hR
#print axioms psiRowStreamBlock
end Q484.Signed.Direct
