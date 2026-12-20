import Q484.Katz.Entry77FramesSame
import Q484.Katz.Entry77TrimData
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

open Q484.Mixed Q484.Local Q484.Spectral Q484.MovingCompare
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
theorem Entry77Frames.trimmed {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    run_tac
    let ctx ← Lean.getLCtx
    let tgt ← Lean.Elab.Tactic.getMainTarget
    let mut found := #[]
    let mut out := ""
    for _ in [:12] do
      let bad := fun (e : Lean.Expr) => e.isFVar && (ctx.find? e.fvarId!).isNone && !(found.contains e.fvarId!)
      let some v := tgt.find? bad | break
      found := found.push v.fvarId!
      let mut expr := tgt
      let mut path := ""
      for _ in [:500] do
        expr := expr.consumeMData
        if expr.isApp && (expr.appArg!.find? (· == v)).isSome then expr := expr.appArg!
        else if expr.isApp && (expr.appFn!.find? (· == v)).isSome then expr := expr.appFn!
        else if let .letE n t val b _ := expr then
          path := path ++ " " ++ n.toString
          expr := if (t.find? (· == v)).isSome then t else if (val.find? (· == v)).isSome then val else b
        else if expr.isLambda || expr.isForall then
          path := path ++ " " ++ expr.bindingName!.toString
          if (expr.bindingDomain!.find? (· == v)).isSome then expr := expr.bindingDomain!
          else expr := expr.bindingBody!
        else break
      out := out ++ " | " ++ (path.takeEnd 75).toString
    Lean.logError m!"{out}"
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∀ (lift : ∀ v, D v →+* K) (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)),
    (∀ v, (T v).map (lift v) = B) →
    let pt := fun v => entry77Pt (T v)
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m),
      let k := 2 * degreeBound q
      ∀ {d N' : ℕ} [NeZero N'] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N') → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (r J₁ J₀ : ℕ)
      [Nonempty (JetIndex d J₀)] [Fintype (BoundedFrequency d r)]
      (χ : (Fin k × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin k × β) → G → Fin d → ZMod N')
      (recvHeight : ℝ) (fw : complexBallApproximation L)
      (R : ℝ) (hr : 0 ≤ R) (c : ℕ) (costU recv arch : ℝ)
      (a : BoundedFrequency d r → G → (Fin d → ℕ) → L)
      (data : jetRowCosts p (markedPlace (algebraMap F K)) J₀ (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
      (poly : BoundedFrequency d r → G → (Fin d → ℕ) → MvPolynomial (MarkParam (Fin 2) Empty) L)
      (hv : 0 ≤ recvHeight) (prec M : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ M)
      (hsize : recv ≤ M) (hbc : recvHeight ≤ M)
      (hχ : ∀ t, Function.Injective (χ t)) (hζ : ζ ^ N' = 1) (ha : ¬ p ∣ Fintype.card G)
      (price : (2:ℝ)^(Real.logb 2 p * ((J₁ + full.card * (r-1) : ℕ) : ℝ)) ≤ (2:ℝ)^M),


    let σ := fun v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) => algebraMap L (D v)
    let raw := fun u => productJet J₀ (a u)
    ∀ (shift : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → Equiv.Perm G) (except : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Finset G),
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let e := ⌈M / (Real.log p / Real.log 2)⌉₊
    let precisionExponent := 2 * e + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ v (a u y j) - eval (pt v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*prec)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ (degree : ℕ) (archT costT : ℝ), 0 ≤ archT →
    (∀ u y j, (∑ t, j t) ≤ J₀ → (poly u y j).totalDegree ≤ degree) →
    (∀ (τ : L →+* ℂ) u y j, (∑ t, j t) ≤ J₀ → ∀ m₀, ‖τ ((poly u y j).coeff m₀)‖ ≤ archT) →
    jointEnvelope (fun z => ∃ u y j, (∑ t, j t) ≤ J₀ ∧ ∃ m₀,
      (poly u y j).coeff m₀ = z) costT →
    let T₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L := 1
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T₀
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card (JetIndex d J₀ × G) : ℝ) * (Real.exp (ballThreshold L) * (p:ℝ)^precisionExponent / (p:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log p + Real.log (max 1 archLift)
    let H := (2:ℝ)^M
    let ε := (2:ℝ)^(-40*prec)
    let h₀ := fun i : Fin k → Fin d => pureCoordinates _ (Q484.JointCrystal.jetDirection I J L) (idx ∘ i)
    let w := fun i : Fin k → Fin d => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
    let right := jetRight χ freq full J₁ J₀ (movingDirection β h₀) ζ P r
    ∀ target : Prop, (∀ (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L) (correction : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L),
    let repl : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam (Fin 2) Empty) L) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : L →+* MvPolynomial (MarkParam (Fin 2) Empty) L) + (correction v u).map C
    let family : L → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (op v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, (repl v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ∃ t : 𝓞 L, ((p^(2*e):ℕ):L) * correction v u i j = algebraMap (𝓞 L) L t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (correction v u).rank ≤ deleted + (1 - U).rank + (1 - T₀).rank) ∧
    (∀ v u, ((correction v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    (∀ (τ : L →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : L →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU →
    let left := fun (v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L))) (_ : Fin k × β) => repl v
    let left₀ := fun (_ : Fin k × β) (u : BoundedFrequency d r) => raw u * U
    let rawLetters := singleLetters (RetainedBox full r J₁) (Subtype P) left₀ right
    let replLetters := fun v => modelReplacement P full r J₁ J₀ (left v) w χ ζ freq
    (∀ v l a b, ‖algebraMap L (D v) (rawLetters l a b)‖ ≤ H) ∧
    (receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
    ∀ v l a b, localPair H ε (algebraMap L (D v) (rawLetters l a b))
      (MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v)) (replLetters v l a b)))) → target) → target := by
  run_tac
    let ctx ← Lean.getLCtx
    let tgt ← Lean.Elab.Tactic.getMainTarget
    let mut found := #[]
    let mut out := ""
    for _ in [:12] do
      let bad := fun (e : Lean.Expr) => e.isFVar && (ctx.find? e.fvarId!).isNone && !(found.contains e.fvarId!)
      let some v := tgt.find? bad | break
      found := found.push v.fvarId!
      let mut expr := tgt
      let mut path := ""
      for _ in [:500] do
        expr := expr.consumeMData
        if expr.isApp && (expr.appArg!.find? (· == v)).isSome then expr := expr.appArg!
        else if expr.isApp && (expr.appFn!.find? (· == v)).isSome then expr := expr.appFn!
        else if let .letE n t val b _ := expr then
          path := path ++ " " ++ n.toString
          expr := if (t.find? (· == v)).isSome then t else if (val.find? (· == v)).isSome then val else b
        else if expr.isLambda || expr.isForall then
          path := path ++ " " ++ expr.bindingName!.toString
          if (expr.bindingDomain!.find? (· == v)).isSome then expr := expr.bindingDomain!
          else expr := expr.bindingBody!
        else break
      out := out ++ " | " ++ (path.takeEnd 75).toString
    Lean.logError m!"{out}"
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  intro D lift T hT pt I J fi de ei ej q m y k d N' nn β G fb db gg ag fg dg idx P fp dp full r J₁ J₀ ne bf
  intro χ ζ freq recvHeight fw R hr c costU recv arch a data poly hv prec M hP hM hsize hbc hχ hζ ha price
  intro σ raw shift except op mask e m' deleted hbad ht hraw degree archT costT harchT hd hTA envT
    T₀ corr archU archLift costLift H ε h₀ w right target run
  letI : Fintype (Col (Fin 2) Empty) := colFintype (Fin 2) Empty
  have ht₀ :=
    entry77_trim_data p (markedPlace (algebraMap F K)) recvHeight fw R hr c costU recv arch a data
      Empty.elim Empty.elim poly hv prec M hP hM hsize hbc pt shift except deleted hbad ht hraw degree archT costT harchT hd hTA envT
  cases ht₀ with
  | intro U hU =>
    cases hU with
    | intro correction hcor =>
      have hl := hcor.2.2.2.2.2.2.2.2.2.2.2
      have rr := run U correction
      apply rr
      · exact ⟨hcor.1,hcor.2.1,hcor.2.2.1,hcor.2.2.2.1,hcor.2.2.2.2.1,hcor.2.2.2.2.2.1,hcor.2.2.2.2.2.2.1,hcor.2.2.2.2.2.2.2.1,hcor.2.2.2.2.2.2.2.2.1,hcor.2.2.2.2.2.2.2.2.2.1,hcor.2.2.2.2.2.2.2.2.2.2.1⟩
      intro left left₀ raw' repl'
      exact frames.pricedAt L p hn hb hπ lift T hT q y idx P full r J₁ J₀ left χ ζ freq left₀ H ε
        (by unfold H; positivity) (by unfold ε; positivity) hχ hζ ha price (fun v _ => hl v)
#print axioms Entry77Frames.trimmed
end Q484.Katz












