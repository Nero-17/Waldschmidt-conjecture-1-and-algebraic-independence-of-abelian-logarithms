import Q484.Curve.SectionTwelveSplitRight
namespace Q484.Curve
open Matrix Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n a b : ℕ} [NeZero n]
set_option maxHeartbeats 1600000

theorem splitPair (X : V →ₗ[F] Matrix (Fin n) (Fin a) F)
    (Z : V →ₗ[F] Matrix (Fin n) (Fin b) F)
    (sx : Function.Surjective X) (sz : Function.Surjective Z)
    (ker : ∀ x, X x = 0 ↔ Z x = 0)
    (P : (Matrix (Fin n) (Fin n) F)ˣ)
    (act : ∀ (M : Matrix (Fin n) (Fin n) F) x, ∃ y, X y = M * X x ∧
      P.inv * Z y = M * (P.inv * Z x)) :
    a = b ∧ ∃ (Q : Matrix (Fin a) (Fin b) F) (R : Matrix (Fin b) (Fin a) F),
      Q * R = 1 ∧ R * Q = 1 ∧ ∀ x, Z x = P.val * X x * Q := by
  have hk : LinearMap.ker X = LinearMap.ker Z := by
    ext x
    exact ker x
  have he := X.finrank_range_add_finrank_ker.trans Z.finrank_range_add_finrank_ker.symm
  rw [hk,LinearMap.range_eq_top.mpr sx,LinearMap.range_eq_top.mpr sz,finrank_top,finrank_top] at he
  have hm (c : ℕ) : finrank F (Matrix (Fin n) (Fin c) F) = n * c := by
    change finrank F (Fin n → Fin c → F) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  rw [hm,hm] at he
  refine ⟨Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (Nat.add_right_cancel he),?_⟩
  let Y : V →ₗ[F] Matrix (Fin n) (Fin b) F :=
    { toFun := fun x => P.inv * Z x
      map_add' := by intros; rw [map_add,Matrix.mul_add]
      map_smul' := by intros; rw [map_smul,Matrix.mul_smul]; rfl }
  have back (x) : P.val * Y x = Z x := by
    change P.val * (P.inv * Z x) = _
    rw [← Matrix.mul_assoc,P.val_inv,Matrix.one_mul]
  have sy : Function.Surjective Y := by
    intro M
    obtain ⟨x,hx⟩ := sz (P.val * M)
    refine ⟨x,?_⟩
    change P.inv * Z x = M
    rw [hx,← Matrix.mul_assoc,P.inv_val,Matrix.one_mul]
  obtain ⟨Q,hQ⟩ := splitRight X Y sx (by
    intro x hx
    change P.inv * Z x = 0
    rw [(ker x).mp hx,Matrix.mul_zero]) act
  obtain ⟨R,hR⟩ := splitRight Y X sy (by
    intro x hx
    apply (ker x).mpr
    rw [← back,hx,Matrix.mul_zero]) (by
      intro M x
      obtain ⟨y,h,k⟩ := act M x
      exact ⟨y,k,h⟩)
  refine ⟨Q,R,splitRightCancel (n := n) Q R ?_,splitRightCancel (n := n) R Q ?_,?_⟩
  · intro M
    obtain ⟨x,rfl⟩ := sx M
    rw [← hQ,← hR]
  · intro M
    obtain ⟨x,rfl⟩ := sy M
    rw [← hR,← hQ]
  · intro x
    rw [← back,hQ,Matrix.mul_assoc]

end Q484.Curve
