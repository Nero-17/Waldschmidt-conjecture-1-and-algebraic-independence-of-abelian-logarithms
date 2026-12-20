import Q484.HeightFull.ChosenDirectMeasured
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance chosenGridAdd {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) := inferInstanceAs (AddCommGroup (Fin d → ZMod N))
theorem chosen_grid_costs {F S E : Type} [Fintype S] [Field F] [NumberField F]
    {d J N : ℕ} [NeZero N] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (a : S → Multiplicative (Fin d → ZMod N) → (Fin d → ℕ) → E → F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ) :
    jetRowCosts q place J a R c cost recv arch ↔
    jetRowCosts (I := Fin d → ZMod N) q place J (fun u y => a u (Multiplicative.ofAdd y)) R c cost recv arch := by
  rfl
#print axioms chosen_grid_costs
theorem chosen_direct_grid {F S : Type} [Fintype S] [Field F] [NumberField F]
    {d J N₀ : ℕ} [NeZero N₀]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 2 ≤ R) (c s₀ : ℕ) (hc : (s₀:ℝ) ≤ R^64) (costU recv arch : ℝ)
    (a : S → (Multiplicative (Fin d → ZMod N₀)) → (Fin d → ℕ) → F)
    (data : jetRowCosts (I := Fin d → ZMod N₀) q place J (fun u y k (_ : Unit) => a u (Multiplicative.ofAdd y) k) R c costU recv arch)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀)
    (poly : S → (Multiplicative (Fin d → ZMod N₀)) → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts (I := Fin d → ZMod N₀) q place J (fun u y k m => (poly u (Multiplicative.ofAdd y) k).coeff m) R s₀ polyCost polyRecv polyArch)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × (Multiplicative (Fin d → ZMod N₀))
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ (x : ∀ v : W, MarkParam I₀ J₀ → K v) (shift : W → Equiv.Perm (Multiplicative (Fin d → ZMod N₀)))
      (except : W → S → Finset (Multiplicative (Fin d → ZMod N₀))),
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
  exact chosen_direct_measured (I := Multiplicative (Fin d → ZMod N₀)) q place recvHeight fw R hr c s₀ hc costU recv arch
    (fun u y => a u y) data row col
    (fun u y => poly u y) polyCost polyRecv polyArch pdata hv P M hP hM hsize hbc
#print axioms chosen_direct_grid
end Q484.HeightGrid



