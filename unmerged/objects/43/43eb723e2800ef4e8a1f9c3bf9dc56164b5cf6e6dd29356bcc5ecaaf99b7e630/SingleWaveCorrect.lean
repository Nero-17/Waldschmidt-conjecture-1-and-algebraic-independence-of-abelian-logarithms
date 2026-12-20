import Q484.HeightFull.ActiveShiftRank
import Q484.HeightFull.ActiveWaveCorrect
import Q484.HeightFull.ChosenShiftReindex
import Q484.CompareFull.ExpandAlphabet
namespace Q484.CompareFull
open Q484.Smooth Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {k d m J : ℕ} {β G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "Regs" => (Fin k × β)
local notation "Block" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (Regs → G)) × (Regs → JetIndex d J)))
theorem singleWaveCorrect {I : Type} (τ : K →ₐ[ℚ] ℂ)
    (left : Regs → BoundedFrequency d m → Matrix Block Block K)
    (right : UnitSign → Matrix Rows Rows K) (U : Matrix Block Block K)
    (digits : I → ℤ → List (SingleAlphabet Regs d m)) (good : I → ℤ → Prop)
    (target E : I → ℤ → Matrix Rows Rows ℂ) {ρ δ R : ℝ} {c u : ℕ}
    (hr : 0 < R) (hU : ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card Block : ℝ) * (2 * (c:ℝ)))
    (hlen : ∀ a j, (digits a j).length ≤ u)
    (hE : ∀ a j, good a j → ((target a j - E a j).rank : ℝ) ≤ ρ)
    (he : ∀ a j, good a j → ∀ i b,
      ‖E a j i b - τ (((digits a j).map (singleLetters T Y left right)).prod i b)‖ ≤ δ) :
    ∃ E' : I → ℤ → Matrix Rows Rows ℂ,
      (∀ a j, good a j → ((target a j - E' a j).rank : ℝ) ≤
        ρ + u * ((Fintype.card Rows : ℝ) * (2 * (c:ℝ)) / R^31)) ∧
      ∀ a j, good a j → ∀ i b, ‖E' a j i b - τ (((digits a j).map
        (singleLetters T Y (fun r w => left r w * U) right)).prod i b)‖ ≤ δ := by
  let C : SingleAlphabet Regs d m → Matrix Rows Rows K :=
    Sum.elim (fun p => fieldOriginalShift T Y p.1 U) (fun _ => 1)
  have hc : ∀ z, ((1-C z).rank : ℝ) * R^31 ≤ (Fintype.card Rows : ℝ) * (2 * (c:ℝ)) := by
    rintro (p|s)
    · simp only [C,Sum.elim_inl,fieldOriginalShift_one_sub]
      exact activeShiftRank T Y p.1 (1-U) (by positivity) hU
    · simp only [C,Sum.elim_inr,sub_self,Matrix.rank_zero,Nat.cast_zero,zero_mul]
      positivity
  have eq : singleLetters T Y (fun r w => left r w * U) right =
      fun z => singleLetters T Y left right z * C z := by
    funext z
    cases z <;> simp only [singleLetters,C,Sum.elim_inl,Sum.elim_inr,fieldOriginalShift_mul,Matrix.mul_one]
  rw [eq]
  exact activeWaveCorrect τ _ C digits good target E hr hc hlen hE he
#print axioms singleWaveCorrect
end Q484.CompareFull
