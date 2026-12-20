import Q484.HeightFull.ChosenMaskedPrices
import Q484.SignedFull.ActualTailTrimArch
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosen_split_tail {F I S : Type} [Fintype S] [Field F] [NumberField F]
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
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    ∃ U : Matrix Y Y F,
      ∃ lift : W → S → Matrix Y Y F,
      (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))) ∧
      (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ (Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2) ∧
      (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z)
        ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
      jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t)
        (2 * (e:ℝ) * Real.log q + Real.log (max 1 ((Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2))) ∧
      (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank) ∧
      ∀ v u i j,
        let repl := eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
        localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j)))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad ht hraw T hT corr
  obtain ⟨U,hr,henv,hL,hLA⟩ := commonPhysicalJet q place recvHeight fw sample hs p B c hp R
    hr hp' bad bad' hf ha H hh hb a hrow b aa reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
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
  obtain ⟨lift,hden,harch,hj,hl,_,pair⟩ := chosen_erased_lift row col scale idx q (receiveField F q place)
    σ x (vPrime (F := F) (NeZero.ne place)) (receive_compatible F q place)
    (receive_dense F q place) fw op raw U corr mask deleted M P hM hP hu
    _ _ hb' (by positivity : 0 ≤ (sample.card.factorial:ℝ)^c) ((le_max_right _ _).trans hsize)
    (fun v i j => hT v (productPerm d J (shift v) i) (productPerm d J (shift v) j))
    hh' he (fun v u i j => (hL v u i j).trans hsize)
  exact ⟨U,lift,hLA,harch,hden,hr,henv,hj,fun v u => (hl v u).1.trans (hl v u).2,pair⟩
#print axioms chosen_split_tail
end Q484.HeightGrid
