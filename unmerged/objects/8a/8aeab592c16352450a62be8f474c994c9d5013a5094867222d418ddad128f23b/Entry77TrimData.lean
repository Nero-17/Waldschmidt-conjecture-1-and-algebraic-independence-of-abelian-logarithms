import Q484.Katz.Entry77TrimLeft
import Q484.MixedFull.ProductJetEnvelope
import Q484.HeightFull.ChosenSignedCorrectedDegree
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem entry77_trim_data {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 0 ≤ R) (c : ℕ) (costU recv arch : ℝ)
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight ≤ M) :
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
      ‖σ v (a u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ (degree : ℕ) (archT costT : ℝ), 0 ≤ archT →
    (∀ u y j, (∑ t, j t) ≤ J → (poly u y j).totalDegree ≤ degree) →
    (∀ (τ : F →+* ℂ) u y j, (∑ t, j t) ≤ J → ∀ m₀, ‖τ ((poly u y j).coeff m₀)‖ ≤ archT) →
    jointEnvelope (fun z => ∃ u y j, (∑ t, j t) ≤ J ∧ ∃ m₀,
      (poly u y j).coeff m₀ = z) costT →
    let T : Matrix Y Y F := 1
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (op v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, (repl v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    (∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) ((repl v u i j))))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad ht hraw degree archT costT harchT hd hTA envT
    T corr archU archLift costLift
  have small (i j : Y) : (∑ t, (i.1.val - j.1.val) t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans i.1.property.le
  have ha : ∀ (τ : F →+* ℂ) u i j m₀,
      ‖τ ((productJet J (poly u) i j).coeff m₀)‖ ≤ archT := by
    intro τ u i j m₀
    simp only [productJet, Q484.Arch.shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    split
    · exact hTA τ u j.2 _ (small i j) m₀
    · simpa using harchT
  have he : jointEnvelope (fun z => ∃ u i j m₀,
      (productJet J (poly u) i j).coeff m₀ = z) costT := by
    apply jointWithZero envT
    rintro _ ⟨u,i,j,m₀,rfl⟩
    simp only [productJet, Q484.Arch.shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    split
    · exact Or.inr ⟨u,j.2,_,small i j,m₀,rfl⟩
    · simp
  obtain ⟨U,lift,res⟩ := entry77_trim_left q place recvHeight fw R hr c costU recv arch a data
    row col poly hv P M hP hM hsize hbc x shift except deleted hbad ht hraw archT costT harchT ha he
  have dop : ∀ v u i j, (op v u i j).totalDegree ≤ degree :=
    fun v u i j => productJet_degree (poly u) degree (hd u)
      (productPerm d J (shift v) i) (productPerm d J (shift v) j)
  refine ⟨U,lift,dop,?_,res⟩
  intro v u i j
  apply chosen_signed_corrected_degree (eraseRows (mask v u) (op v u)) (corr v) (lift v u) _ i j
  intro a b
  simp only [eraseRows, Matrix.of_apply]
  split
  · simp
  · exact dop v u a b
#print axioms entry77_trim_data
end Q484.HeightGrid

