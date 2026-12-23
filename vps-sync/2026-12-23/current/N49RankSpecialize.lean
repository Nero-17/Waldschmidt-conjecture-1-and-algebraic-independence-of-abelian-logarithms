import Mathlib

namespace Q484.N49
open Matrix Module

variable {K L : Type*} [Field K] [Field L]
  {m n : Type*} [Fintype m] [Fintype n]

theorem rankSpecialize (σ : K →+* L) (A : Matrix m n K) :
    (A.map σ).rank = A.rank := by
  classical
  let f := A.mulVecLin
  let b : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    (Module.finBasis K (LinearMap.range f)).equivFun
  let P := (LinearMap.range f).subtype.comp b.symm.toLinearMap
  let Q := b.toLinearMap.comp f.rangeRestrict
  have hi : Function.Injective P :=
    (LinearMap.range f).subtype_injective.comp b.symm.injective
  have hs : Function.Surjective Q :=
    b.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨U,hu⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨V,hv⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hpq : P.comp Q = Matrix.toLin' A := by
    rw [Matrix.toLin'_apply']
    apply LinearMap.ext
    intro x
    change (b.symm (b (f.rangeRestrict x))).val = f x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have fac : P.toMatrix' * Q.toMatrix' = A := by
    rw [← LinearMap.toMatrix'_comp, hpq, LinearMap.toMatrix'_toLin']
  have left : U.toMatrix' * P.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp, hu, LinearMap.toMatrix'_id]
  have right : Q.toMatrix' * V.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp, hv, LinearMap.toMatrix'_id]
  have mapped : A.map σ = P.toMatrix'.map σ * Q.toMatrix'.map σ := by
    exact (congrArg (fun M : Matrix m n K => M.map σ) fac.symm).trans Matrix.map_mul
  have sandwich : U.toMatrix'.map σ * A.map σ * V.toMatrix'.map σ =
      (1 : Matrix (Fin A.rank) (Fin A.rank) L) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    have h : U.toMatrix' * A * V.toMatrix' = 1 := by
      calc
        _ = U.toMatrix' * (P.toMatrix' * Q.toMatrix') * V.toMatrix' := by rw [fac]
        _ = 1 := by rw [← Matrix.mul_assoc, left, Matrix.one_mul, right]
    rw [h]
    ext i j
    simp [Matrix.one_apply, apply_ite σ]
  apply le_antisymm
  · calc
      _ = (P.toMatrix'.map σ * Q.toMatrix'.map σ).rank := congrArg Matrix.rank mapped
      _ ≤ (P.toMatrix'.map σ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin A.rank) := Matrix.rank_le_card_width _
      _ = A.rank := Fintype.card_fin _
  · calc
      A.rank = (1 : Matrix (Fin A.rank) (Fin A.rank) L).rank := by
        rw [Matrix.rank_one, Fintype.card_fin]
      _ = (U.toMatrix'.map σ * A.map σ * V.toMatrix'.map σ).rank :=
        congrArg Matrix.rank sandwich.symm
      _ ≤ (U.toMatrix'.map σ * A.map σ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (A.map σ).rank := Matrix.rank_mul_le_right _ _

theorem jointRankSpecialize {ι : Type*} [Fintype ι]
    {rows : ι → Type*} [∀ j, Fintype (rows j)]
    (σ : K →+* L) (blocks : ∀ j, Matrix (rows j) n K) :
    (Matrix.of (fun i : Sigma rows => fun k : n => σ (blocks i.1 i.2 k))).rank =
    (Matrix.of (fun i : Sigma rows => fun k : n => blocks i.1 i.2 k)).rank :=
  rankSpecialize σ (Matrix.of (fun i : Sigma rows => fun k : n => blocks i.1 i.2 k))

end Q484.N49
