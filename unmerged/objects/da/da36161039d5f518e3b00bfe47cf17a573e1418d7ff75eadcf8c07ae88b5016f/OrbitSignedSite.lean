import Q484.SignedFull.OrbitWithLift
import Q484.SignedFull.RightEntries

namespace Q484.MovingCompare
open Q484.MovingCompare Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

variable {Ξ : Type} {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

open Q484.HeightGrid Q484.Crystal Q484.Criterion MvPolynomial

theorem OrbitLetters.atSignedSite {I J V : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (v : OrbitLetters τ g x Z digits)
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (op : Ξ → Matrix X X (MvPolynomial V K)) {L : ℕ} (node : MarkParam I J → Fin L)
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K)
    (hsite : ∀ a, (op a).map (eval (fun i => (signedSite row col scale idx node i : K))) = Z a) :
    let raw : Ξ → Matrix X X (MvPolynomial V K) := fun a => op a * corr.map (C : K →+* MvPolynomial V K) + (lift a).map C
    let coef := fun a (k : X × X) => chartSubstitution row col scale idx (raw a k.1 k.2)
    let sample := sampledLetters (entryBasis (F := K)) coef Finset.univ (fun i => gridNode K (node i))
    ∃ w : OrbitLetters τ g x sample digits, Fintype.card w.A = Fintype.card v.A ∧
      Fintype.card w.I = Fintype.card v.I ∧ Fintype.card w.H = Fintype.card v.H ∧
      w.U = v.U ∧ w.V = v.V ∧ w.digitSize = v.digitSize ∧
      w.digitError = v.digitError ∧ w.matrixSize = v.matrixSize ∧
      (∀ a, (w.error a).rank ≤ (v.error a).rank + (1-corr).rank + (lift a).rank) ∧
      (∀ a, w.cost a = v.cost a) := by
  intro raw coef sample
  have hs : sample = fun a => Z a * corr + lift a := by
    unfold sample coef
    rw [sampled_signed_entries row col scale idx raw node]
    funext a
    rw [← hsite a]
    ext i j : 1
    simp only [raw,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,
      map_add,map_sum,map_mul,eval_C]
  rw [hs]
  exact ⟨v.withLift corr lift,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,v.withLift_bound corr lift,
    fun _ => rfl⟩

end Q484.MovingCompare

