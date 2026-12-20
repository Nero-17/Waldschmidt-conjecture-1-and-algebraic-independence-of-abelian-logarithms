import Q484.PositiveSection.LetterTensorRank
import Q484.CompareFull.ExpandAlphabet
namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.TraceNext
open scoped Classical Kronecker
set_option maxHeartbeats 2000000
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))
theorem directSingleRank
    (raw : BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {R₀ : ℝ} {c : ℕ} (hr : 0 ≤ R₀)
    (hu : ((1-U).rank:ℝ) * R₀^31 ≤ (Fintype.card F:ℝ) * (2*(c:ℝ)))
    (z : SingleAlphabet R d m) :
    ((singleLetters T Y (fun _ a => raw a) right z -
      singleLetters T Y (fun _ a => raw a * U) right z).rank : ℝ)*R₀^31 ≤
      (Fintype.card Rows:ℝ)*(2*(c:ℝ)) := by
  rcases z with ⟨r,a⟩ | t
  case inr => simp only [singleLetters,Sum.elim_inr,sub_self,Matrix.rank_zero,Nat.cast_zero,zero_mul]; positivity
  let Q := Y × T × ({j : R // j ≠ r} → F)
  let e : Rows → Q × F := fun i => ((i.1,i.2.1.1,fun j => (i.2.2 j.val,i.2.1.2 j.val)),(i.2.2 r,i.2.1.2 r))
  have hc : Fintype.card Rows = Fintype.card Q * Fintype.card F := by
    have he : Fintype.card {j : R // j ≠ r} + 1 = Fintype.card R := by
      have hpos := Fintype.card_pos_iff.mpr (show Nonempty R from ⟨r⟩)
      simpa using Nat.sub_add_cancel hpos
    simp only [Q,Fintype.card_prod,Fintype.card_fun]
    rw [← show Fintype.card {j : R // j ≠ r} + 1 = Fintype.card (Fin k) * Fintype.card β by rw [he,Fintype.card_prod],
      pow_succ,pow_succ,mul_pow]
    ring
  have eq : fieldOriginalShift T Y r (raw a) - fieldOriginalShift T Y r (raw a * U) =
      ((1 : Matrix Q Q K) ⊗ₖ (raw a - raw a * U)).submatrix e e := by
    ext i j : 1
    have he : (e i).1 = (e j).1 ↔ i.1 = j.1 ∧ i.2.1.1 = j.2.1.1 ∧
        ∀ b, b ≠ r → (i.2.2 b,i.2.1.2 b) = (j.2.2 b,j.2.1.2 b) := by
      rw [Prod.ext_iff, Prod.ext_iff (x := (e i).1.2)]
      simp only [e,funext_iff,Subtype.forall]
    rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply]
    by_cases hv : (e i).1 = (e j).1
    · rw [if_pos hv]
      obtain ⟨h₁,h₂,h₃⟩ := he.mp hv
      simp only [Matrix.sub_apply,fieldOriginalShift,Matrix.of_apply,originalEquiv,Equiv.coe_fn_mk]
      simpa [e,h₁,h₂] using (show (if ∀ b, b ≠ r → (i.2.2 b,i.2.1.2 b) = (j.2.2 b,j.2.1.2 b) then raw a (i.2.2 r,i.2.1.2 r) (j.2.2 r,j.2.1.2 r) else 0) - (if ∀ b, b ≠ r → (i.2.2 b,i.2.1.2 b) = (j.2.2 b,j.2.1.2 b) then (raw a * U) (i.2.2 r,i.2.1.2 r) (j.2.2 r,j.2.1.2 r) else 0) = _ from by rw [if_pos h₃,if_pos h₃]; rfl)
    rw [if_neg hv,zero_mul]
    have hvv := mt he.mpr hv
    simp only [
      Matrix.sub_apply,fieldOriginalShift,Matrix.of_apply,originalEquiv,Equiv.coe_fn_mk]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2.1.1 = j.2.1.1 <;>
      simp [e,h₁,h₂]
    all_goals simp_all
  simp only [singleLetters,Sum.elim_inl,eq]
  have h : (raw a - raw a * U).rank ≤ (1-U).rank := by
    rw [show raw a - raw a * U = raw a * (1-U) by rw [Matrix.mul_sub,Matrix.mul_one]]
    exact Matrix.rank_mul_le_right _ _
  have hh := (Matrix.rank_submatrix_le ((1 : Matrix Q Q K) ⊗ₖ (raw a - raw a * U)) e e).trans
    ((rank_kronecker_le _ _).trans (Nat.mul_le_mul (1 : Matrix Q Q K).rank_le_card_width h))
  rw [hc,Nat.cast_mul,mul_assoc (Fintype.card Q:ℝ)]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity : 0 ≤ R₀^31)).trans ?_
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
#print axioms directSingleRank
end Q484.CompareFull






