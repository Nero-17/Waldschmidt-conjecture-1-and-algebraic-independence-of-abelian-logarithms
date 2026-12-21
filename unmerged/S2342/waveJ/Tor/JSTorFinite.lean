import JPTorPoints
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))
    (N : ℕ) (b : Over.mk s ⟶ A.variety)
theorem fwPoint_translate_injective :
    Function.Injective (fun t : fwPointKernel A s N => t.val * b) := by
  intro t u h
  exact Subtype.ext (mul_right_cancel h)
theorem fwPoint_translate_pow (t : fwPointKernel A s N) :
    (t.val * b) ^ N = b ^ N := by
  have ht : t.val ^ N = 1 := t.property
  rw [mul_pow, ht, one_mul]
noncomputable def fwPoint_translate_equiv :
    ↥(fwPointKernel A s N) ≃ {x : Over.mk s ⟶ A.variety // x ^ N = b ^ N} where
  toFun t := ⟨t.val * b, fwPoint_translate_pow A s N b t⟩
  invFun x := ⟨x.val * b⁻¹, by
    change (x.val * b⁻¹) ^ N = 1
    rw [mul_pow, inv_pow, x.property, mul_inv_cancel]⟩
  left_inv t := Subtype.ext (mul_inv_cancel_right t.val b)
  right_inv x := Subtype.ext (inv_mul_cancel_right x.val b)
theorem fwPoint_bad_translate_card
    [Fintype (fwPointKernel A s N)]
    (Z : Set (Over.mk s ⟶ A.variety)) (T : Finset (Over.mk s ⟶ A.variety))
    (hT : ∀ x : Over.mk s ⟶ A.variety, x ^ N = b ^ N → x ∈ Z → x ∈ T) :
    (Finset.univ.filter (fun t : fwPointKernel A s N => t.val * b ∈ Z)).card ≤ T.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t : fwPointKernel A s N => t.val * b)
  · intro t ht
    exact hT _ (fwPoint_translate_pow A s N b t) (Finset.mem_filter.mp ht).2
  · exact (fwPoint_translate_injective A s N b).injOn
theorem fwPoint_bad_family [Fintype (fwPointKernel A s N)] {Test : Type}
    (a : Test → (Over.mk s ⟶ A.variety)) (Z : Set (Over.mk s ⟶ A.variety))
    (M : ℕ) (count : ∀ b : Over.mk s ⟶ A.variety, ∃ T : Finset (Over.mk s ⟶ A.variety),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b ^ N → x ∈ Z → x ∈ T) ∧ T.card ≤ M) :
    ∀ j, (Finset.univ.filter (fun t : fwPointKernel A s N => t.val * a j ∈ Z)).card ≤ M := by
  intro j
  obtain ⟨T, hT, hc⟩ := count (a j)
  exact (fwPoint_bad_translate_card A s N (a j) Z T hT).trans hc
end Q484.Local
