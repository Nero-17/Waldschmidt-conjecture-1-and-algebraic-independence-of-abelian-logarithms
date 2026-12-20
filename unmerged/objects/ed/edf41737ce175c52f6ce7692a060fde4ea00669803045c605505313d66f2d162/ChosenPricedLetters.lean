import Q484.MixedFull.JetRowCosts
import Q484.HeightFull.ChosenSplitPrices
import Q484.HeightFull.ChosenActualLetters
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosen_priced_letters {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 0 ≤ R) (c s₀ : ℕ) (costU recv arch : ℝ)
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
    {I₀ J₀ V : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (C₀ : ℝ) (hc : 0 ≤ C₀)
    (hbc : (2:ℝ)^recvHeight*C₀ ≤ (2:ℝ)^M) :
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
      ‖σ v (a u y j) - eval (chartArgument row col scale (x v) ∘ idx)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ T : Matrix Y Y F, (∀ v i j, ‖σ v (T i j)‖ ≤ C₀) →

    ∀ (archT costT : ℝ), 0 ≤ archT →
    ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) →
    (∀ (τ : F →+* ℂ) u i j m₀,
      ‖τ (((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀)‖ ≤ archT) →
    jointEnvelope (fun z => ∃ u i j m₀,
      ((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀ = z) costT →
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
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
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F]
      (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits K σ x
        (fun v u => (repl v u).map (chartSubstitution row col scale idx)) (fun u => raw u * U) 1
        (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P := by
  intro W Y K σ raw x shift except op mask e m deleted hbad ht hraw T hT archT costT harchT hrT hTA envT
    corr archU archLift costLift
  obtain ⟨U,hrU,envU,hL,hLA⟩ := physicalJetCosts q place fw hr a data
  have hb' : (2:ℝ)^(-40*P) ≤ (2:ℝ)^recvHeight :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hu : ∀ v u, (mask v u).card ≤ deleted := by
    intro v u
    simpa only [mask, Finset.card_product, Finset.card_univ] using hbad v u
  have hh' : ∀ v u i, i ∉ mask v u → ∀ j, ‖σ v (raw u i j)‖ ≤ (2:ℝ)^recvHeight := by
    rintro v u ⟨k,y⟩ hi ⟨r,z⟩
    have hy : y ∉ except v u := by simpa [mask] using hi
    by_cases hyz : y = z
    · subst z
      unfold raw
      rw [productJet_blockDiagonal, Matrix.blockDiagonal_apply]
      simp only [if_true, Matrix.of_apply]
      split
      · exact hraw v u y hy (k.val-r.val)
          ((Finset.sum_le_sum (fun i _ => Nat.sub_le (k.val i) (r.val i))).trans k.property.le)
      simp <;> positivity
    simp [raw,productJet_blockDiagonal, Matrix.blockDiagonal_apply, hyz] <;> positivity
  have he : ∀ v u i, i ∉ mask v u → ∀ j, ‖σ v (raw u i j) - eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (op v u i j)))‖ ≤ (2:ℝ)^(-40*P) := by
    intro v u i hi j
    rw [chartSubstitution_eval]
    exact productJet_close (J := J) (a u) (poly u) (shift v) (σ v)
      (chartArgument row col scale (x v) ∘ idx) (except v u) (by positivity) (ht v u) i hi j
  obtain ⟨lift,hden,harch,hj,hl0,_,pair⟩ := chosen_erased_lift row col scale idx q (receiveField F q place)
    σ x (vPrime (F := F) (NeZero.ne place)) (receive_compatible F q place)
    (receive_dense F q place) fw op raw U corr mask deleted M P hM hP hu
    _ _ hb' hc hbc
    (fun v i j => hT v (productPerm d J (shift v) i) (productPerm d J (shift v) j))
    hh' he (fun v u i j => (hL v u i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsize))

  have hl := fun v u => (hl0 v u).1.trans (hl0 v u).2
  have hlift (v : W) u : (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank := by
    have eq : 1 - corr v = (1 - T).submatrix (productPerm d J (shift v)) (productPerm d J (shift v)) := by
      ext i j
      simp [corr,waveShear,Matrix.one_apply]
    have h := hl v u
    change (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank at h
    rw [eq,Matrix.rank_submatrix] at h
    exact h
  obtain ⟨hcoeff,henv⟩ := chosenMaskedPrices (fun v => productPerm d J (shift v)) mask
    (fun u => productJet J (poly u)) T lift harchT (by unfold archLift; positivity : 0 ≤ archLift) hTA harch envT hj

  refine ⟨U,lift,hden,hrU,hlift,?_,hLA,hcoeff,henv,chosenTailUnion envU henv,envU,pair,?_⟩
  · intro v u
    have hl₀ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hlift v u)) (pow_nonneg hr 31)
    rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul] at hl₀
    exact hl₀.trans ((add_le_add (add_le_add le_rfl hrU) hrT).trans (le_of_eq (by ring)))
  intro L _ _ _ _ r marks length s H₀ N radius digits
  exact Q484.Signed.Direct.chosen_actual_letters (Base := L) row col r marks H₀ N radius digits
    K σ x _ _ M P hM hP pair
#print axioms chosen_priced_letters
end Q484.HeightGrid
