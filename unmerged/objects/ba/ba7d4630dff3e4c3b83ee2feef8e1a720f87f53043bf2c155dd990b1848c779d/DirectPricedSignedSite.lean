import Q484.SignedFull.ActualStationPrice
import Q484.SignedFull.OrbitWithLift
import Q484.SignedFull.RightEntries

namespace Q484.MovingCompare.Direct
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

theorem atSignedSite {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (v : OrbitLetters τ g x Z digits)
    (row col : J → I)
    (op : Ξ → Matrix X X (MvPolynomial (MarkParam I J) K)) {L : ℕ} (node : MarkParam I J → Fin L)
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K)
    (hsite : ∀ a, (op a).map (eval (fun i => gridNode K (node i))) = Z a) :
    let raw : Ξ → Matrix X X (MvPolynomial (MarkParam I J) K) := fun a => op a * corr.map (C : K →+* MvPolynomial (MarkParam I J) K) + (lift a).map C
    let coef := fun a (k : X × X) => raw a k.1 k.2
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
    rw [sampled_entries raw (fun i => gridNode K (node i))]
    funext a
    rw [← hsite a]
    ext i j : 1
    simp only [raw,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,
      map_add,map_sum,map_mul,eval_C]
  rw [hs]
  exact ⟨v.withLift corr lift,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,v.withLift_bound corr lift,
    fun _ => rfl⟩

open Q484.CompareFull

theorem pricedSignedSite {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {R cap : ℝ} {H b N steps : ℕ}
    {fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop}
    (base : orbitGoal τ g x digits (stationPrice R cap fit) X Z H b N steps)
    (row col : J → I)
    (op : Ξ → Matrix X X (MvPolynomial (MarkParam I J) K)) {L : ℕ} (node : MarkParam I J → Fin L)
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K)
    (rc rl : ℕ) (hrc : (1-corr).rank ≤ rc) (hrl : ∀ a, (lift a).rank ≤ rl)
    (hsite : ∀ a, (op a).map (eval (fun i => gridNode K (node i))) = Z a) :
    let raw : Ξ → Matrix X X (MvPolynomial (MarkParam I J) K) := fun a => op a * corr.map (C : K →+* MvPolynomial (MarkParam I J) K) + (lift a).map C
    let coef := fun a (k : X × X) => raw a k.1 k.2
    let sample := sampledLetters (entryBasis (F := K)) coef Finset.univ (fun i => gridNode K (node i))
    ∃ w : OrbitLetters τ g x sample digits,
      fit H b N steps (Fintype.card w.A) (Fintype.card w.I) (Fintype.card w.H)
        w.U w.V w.digitSize w.digitError ∧
      w.matrixSize = cap ∧
      ∀ t z, ∀ a ∈ digits t z,
        (w.error a).rank ≤ ⌊((H*N^b : ℕ):ℝ) / R^3⌋₊ + rc + rl ∧
        w.cost a ≤ ⌊((H*N^b : ℕ):ℝ) / R^3⌋₊ + rc + rl := by
  intro raw coef sample
  obtain ⟨v,hfit,hm,hr,hc⟩ := base
  obtain ⟨w,ha,hi,hh,hu,hv,hs,he,hmat,herr,hcost⟩ :=
    atSignedSite v row col op node corr lift hsite
  refine ⟨w,?_,hmat.trans hm,?_⟩
  · rw [ha,hi,hh,hu,hv,hs,he]
    exact hfit
  · intro t z a _
    refine ⟨(herr a).trans (Nat.add_le_add (Nat.add_le_add (hr a) hrc) (hrl a)),?_⟩
    rw [hcost]
    exact (hc a).trans ((Nat.le_add_right _ rc).trans (Nat.le_add_right _ rl))

#print axioms pricedSignedSite
end Q484.MovingCompare.Direct


