import Q484.HeightFull.ChosenMaskedPrices
import Q484.HeightFull.ChosenSplitTail
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosen_split_prices {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (a : S → I → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ a u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (a u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {I₀ J₀ V : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^M) :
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
    ∀ T : Matrix Y Y F, (∀ v i j, ‖σ v (T i j)‖ ≤ (sample.card.factorial : ℝ)^c) →

    ∀ (archT costT : ℝ), 0 ≤ archT →
    ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) →
    (∀ (τ : F →+* ℂ) u i j m₀,
      ‖τ (((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀)‖ ≤ archT) →
    jointEnvelope (fun z => ∃ u i j m₀,
      ((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀ = z) costT →
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))
    let costU := (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (4 * (c:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧
    ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl v u i j)))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad ht hraw T hT archT costT harchT hrT hTA envT
    corr archU costU archLift costLift
  obtain ⟨U,lift,hLA,harch,hden,hrU,envU,hj,hl,pair⟩ :=
    chosen_split_tail q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb a hrow b aa
      reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax row col scale idx poly hv P M hP hM hsize
      x shift except deleted hbad ht hraw T hT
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
  refine ⟨U,lift,hden,hrU,hlift,?_,hLA,hcoeff,henv,chosenTailUnion envU henv,pair⟩
  intro v u
  have hl₀ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hlift v u)) (pow_nonneg hr 31)
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul] at hl₀
  exact hl₀.trans ((add_le_add (add_le_add le_rfl hrU) hrT).trans (le_of_eq (by ring)))

#print axioms chosen_split_prices
end Q484.HeightGrid


