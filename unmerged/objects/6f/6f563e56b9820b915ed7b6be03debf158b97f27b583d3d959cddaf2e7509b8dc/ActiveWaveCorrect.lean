import Q484.SignedFull.DirectOrbitWave
import Q484.MovingCompare.OrbitLetters
namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Quant Q484.Spectral
open scoped Classical
set_option maxHeartbeats 1800000
variable {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K] [NumberField K]
theorem activeWordRank (Z : Ξ → Matrix X X K) (U : Ξ → Matrix X X K) (l : List Ξ) {b : ℝ} (hu : ∀ a, ((1-U a).rank:ℝ) ≤ b) :
    (((l.map Z).prod - (l.map (fun a => Z a * U a)).prod).rank:ℝ) ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    let A := (l.map Z).prod
    let B := (l.map (fun a => Z a * U a)).prod
    have h : Z a * A - Z a * U a * B = Z a * (A-B) + Z a * (1-U a) * B := by
      rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    rw [h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans (Nat.cast_le.mpr (rankSumBound _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)).trans ih)
      ((Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))).trans (hu a))
theorem activeWaveCorrect {T : Type} (τ : K →ₐ[ℚ] ℂ) (Z : Ξ → Matrix X X K) (U : Ξ → Matrix X X K)
    (digits : T → ℤ → List Ξ) (good : T → ℤ → Prop)
    (target E : T → ℤ → Matrix X X ℂ) {ρ δ R : ℝ} {c u : ℕ}
    (hr : 0 < R) (hU : ∀ a, ((1-U a).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2 * (c:ℝ)))
    (hlen : ∀ a j, (digits a j).length ≤ u)
    (hE : ∀ a j, good a j → ((target a j - E a j).rank : ℝ) ≤ ρ)
    (he : ∀ a j, good a j → ∀ i k, ‖E a j i k - τ (((digits a j).map Z).prod i k)‖ ≤ δ) :
    ∃ E' : T → ℤ → Matrix X X ℂ,
      (∀ a j, good a j → ((target a j - E' a j).rank : ℝ) ≤
        ρ + u * ((Fintype.card X : ℝ) * (2 * (c:ℝ)) / R^31)) ∧
      ∀ a j, good a j → ∀ i k,
        ‖E' a j i k - τ (((digits a j).map (fun a => Z a * U a)).prod i k)‖ ≤ δ := by
  let Δ := fun a j => (((digits a j).map Z).prod -
    ((digits a j).map (fun a => Z a * U a)).prod).map τ.toRingHom
  refine ⟨fun a j => E a j - Δ a j,?_,?_⟩
  · intro a j hj
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    have h : ((Δ a j).rank:ℝ) ≤ (u:ℝ) * ((Fintype.card X:ℝ) * (2 * (c:ℝ)) / R^31) := by
      refine (Nat.cast_le.mpr (mapped_rank_le _ τ.toRingHom)).trans ?_
      refine (activeWordRank Z U _ (b := (Fintype.card X:ℝ) * (2 * (c:ℝ)) / R^31)
        (fun a => (le_div_iff₀ (by positivity : 0 < R^31)).mpr (hU a))).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen a j)) (by positivity)
    refine le_trans (Nat.cast_le.mpr (rankSumBound _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (hE a j hj) h
  · intro a j hj i k
    simp only [Δ,Matrix.sub_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub]
    convert he a j hj i k using 2
    abel
#print axioms activeWaveCorrect
end Q484.MovingCompare

