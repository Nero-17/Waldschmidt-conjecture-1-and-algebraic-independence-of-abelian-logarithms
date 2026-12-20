import Q484.Readout.CDLevels

open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open CategoryTheory Q484.Geometry Q484.Mixed Q484.Readout

variable {L : Type} [Field L] (B : AbelianVariety L) (R : B.points)
    (K : Type) [Field K] [Algebra L K]

/-- The action of a base-field scheme morphism on the product points. -/
noncomputable def actionCDEval (φ : productScheme B Unit ⟶ productScheme B Unit)
    (x : productPoints B Unit K) : productPoints B Unit K :=
  (productSchemePoints B Unit K).symm (productSchemePoints B Unit K x ≫ φ)

/-- Checcoli–Dill, Theorem 17, lower inclusion for the point (R,1).
The endomorphisms in (7.1) are defined over L and preserve addition on field points. -/
def ActionCDLower : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ q : productPoints B Unit K,
    N • q = extendMarked B Unit (R, 0) →
    ∀ x : productPoints B Unit K, N • x = 0 →
    (∀ φ : productScheme B Unit ⟶ productScheme B Unit,
      (∀ (F : Type) [Field F] [Algebra L F] (y z : productPoints B Unit F),
        actionCDEval B F φ (y + z) = actionCDEval B F φ y + actionCDEval B F φ z) →
      actionCDEval B K φ (B.extend K R, 0) = 0 → actionCDEval B K φ x = 0) →
    ∃ σ : K ≃ₐ[L] K, (∀ y : productPoints B Unit K, N • y = 0 → act B Unit σ y = y) ∧
      act B Unit σ q - q = c • x

theorem actionCDDivision (lower : ActionCDLower B R K) : CD17 B R K := by
  obtain ⟨c, hc, h⟩ := lower
  refine ⟨c, hc, ?_⟩
  intro N hN Q hQ x hx kill
  apply h N hN (Q, 0) hQ x hx
  intro φ add zero
  let f : productPoints B Unit K →+ productPoints B Unit K :=
    { toFun := actionCDEval B K φ
      map_zero' := by
        have he := add K 0 0
        rw [zero_add] at he
        exact add_left_cancel (a := actionCDEval B K φ 0) (he.symm.trans (add_zero _).symm)
      map_add' := add K }
  have hf : f ∈ cdEndos B K := by
    refine ⟨φ, fun y => ?_⟩
    exact (productSchemePoints B Unit K).apply_symm_apply _
  exact kill f hf zero

#print axioms actionCDDivision
end Q484.HeightFull



