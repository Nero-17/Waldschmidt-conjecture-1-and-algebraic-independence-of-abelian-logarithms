import Q484.CompareFull.TransportField
import Q484.Compression.KronRank
namespace Q484.CompareFull
open Q484.TraceNext Q484.Compression
open scoped Classical Kronecker
set_option maxHeartbeats 1600000
variable {K I G A : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    (T Y : Type) [Fintype T] [Fintype Y] [DecidableEq T] [DecidableEq Y]
local notation "Rows" => (Y × ((T × (I → G)) × (I → A)))
theorem activeShiftRank (i : I) (M : Matrix (A × G) (A × G) K)
    {R b : ℝ} (hr : 0 ≤ R)
    (hm : (M.rank:ℝ) * R ≤ (Fintype.card (A × G):ℝ) * b) :
    ((fieldOriginalShift T Y i M).rank:ℝ) * R ≤ (Fintype.card Rows:ℝ) * b := by
  let P := T × Y × ({j : I // j ≠ i} → A × G)
  let e : (T × Y × (I → A × G)) ≃ P × (A × G) :=
    { toFun := fun x => ((x.1,x.2.1,fun j => x.2.2 j.val),x.2.2 i)
      invFun := fun x => (x.1.1,x.1.2.1,fun j => if h : j ≠ i then x.1.2.2 ⟨j,h⟩ else x.2)
      left_inv := by
        intro x
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext j
        by_cases h : j ≠ i
        · exact dif_pos h
        · have hj := not_not.mp h; subst j; simp
      right_inv := by
        intro x
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
        · funext j
          exact dif_pos j.property
        · exact dif_neg (not_not.mpr rfl) }
  let f := (originalEquiv T Y I G A).trans e
  have he : fieldOriginalShift T Y i M =
      ((1 : Matrix P P K) ⊗ₖ M).submatrix f f := by
    ext x y : 1
    have iff : (f x).1 = (f y).1 ↔
        (originalEquiv T Y I G A x).1 = (originalEquiv T Y I G A y).1 ∧
        (originalEquiv T Y I G A x).2.1 = (originalEquiv T Y I G A y).2.1 ∧
        ∀ j, j ≠ i → (originalEquiv T Y I G A x).2.2 j = (originalEquiv T Y I G A y).2.2 j := by
      simp only [f,Equiv.trans_apply,e,Equiv.coe_fn_mk,Prod.mk.injEq,funext_iff,Subtype.forall]
      exact Prod.ext_iff.trans (and_congr Iff.rfl (Prod.ext_iff.trans (and_congr Iff.rfl (funext_iff.trans Subtype.forall))))
    rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply]
    simp only [fieldOriginalShift,Matrix.of_apply,iff,ite_mul,one_mul,zero_mul,ite_and]
    rfl
  have h := (Matrix.rank_submatrix_le ((1 : Matrix P P K) ⊗ₖ M) f f).trans
    ((rank_kronecker_le _ _).trans (Nat.mul_le_mul_right _ (1 : Matrix P P K).rank_le_card_width))
  rw [he,Fintype.card_congr f,Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr).trans ?_
  rw [Nat.cast_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)
#print axioms activeShiftRank
end Q484.CompareFull

