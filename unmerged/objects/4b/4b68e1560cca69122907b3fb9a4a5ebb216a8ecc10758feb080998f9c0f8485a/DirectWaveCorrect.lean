import Q484.SignedFull.DirectOrbitWave
import Q484.MovingCompare.OrbitLetters
namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Quant Q484.Spectral
open scoped Classical
set_option maxHeartbeats 1800000
variable {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K] [NumberField K]
theorem directWordRank (Z : Ξ → Matrix X X K) (U : Matrix X X K) (l : List Ξ) :
    ((l.map Z).prod - (l.map (fun a => Z a * U)).prod).rank ≤ l.length * (1-U).rank := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    let A := (l.map Z).prod
    let B := (l.map (fun a => Z a * U)).prod
    have h : Z a * A - Z a * U * B = Z a * (A-B) + Z a * (1-U) * B := by
      rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    rw [h,Nat.add_mul,one_mul]
    exact (rankSumBound _ _).trans (Nat.add_le_add
      ((Matrix.rank_mul_le_right _ _).trans ih)
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))

theorem directWaveCorrect {T : Type} (τ : K →ₐ[ℚ] ℂ) (Z : Ξ → Matrix X X K) (U : Matrix X X K)
    (digits : T → ℤ → List Ξ) (good : T → ℤ → Prop)
    (target E : T → ℤ → Matrix X X ℂ) {ρ δ R : ℝ} {c u : ℕ}
    (hr : 0 < R) (hU : ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2 * (c:ℝ)))
    (hlen : ∀ a j, (digits a j).length ≤ u)
    (hE : ∀ a j, good a j → ((target a j - E a j).rank : ℝ) ≤ ρ)
    (he : ∀ a j, good a j → ∀ i k, ‖E a j i k - τ (((digits a j).map Z).prod i k)‖ ≤ δ) :
    ∃ E' : T → ℤ → Matrix X X ℂ,
      (∀ a j, good a j → ((target a j - E' a j).rank : ℝ) ≤
        ρ + u * ((Fintype.card X : ℝ) * (2 * (c:ℝ)) / R^31)) ∧
      ∀ a j, good a j → ∀ i k,
        ‖E' a j i k - τ (((digits a j).map (fun a => Z a * U)).prod i k)‖ ≤ δ := by
  let Δ := fun a j => (((digits a j).map Z).prod -
    ((digits a j).map (fun a => Z a * U)).prod).map τ.toRingHom
  refine ⟨fun a j => E a j - Δ a j,?_,?_⟩
  · intro a j hj
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    have h : (Δ a j).rank ≤ u * (1-U).rank :=
      (mapped_rank_le _ τ.toRingHom).trans ((directWordRank Z U _).trans
        (Nat.mul_le_mul_right _ (hlen a j)))
    have hc : ((Δ a j).rank:ℝ) ≤ (u:ℝ) * ((1-U).rank:ℝ) := by exact_mod_cast h
    refine le_trans (Nat.cast_le.mpr (rankSumBound _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (hE a j hj) (hc.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity : 0 < R^31)).mpr hU) (by positivity)))
  · intro a j hj i k
    simp only [Δ,Matrix.sub_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub]
    convert he a j hj i k using 2
    abel
#print axioms directWaveCorrect
end Q484.MovingCompare
