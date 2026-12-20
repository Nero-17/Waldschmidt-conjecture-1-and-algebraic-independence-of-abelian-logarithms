import Q484.SingleCrystal.WindowBernardi

namespace Q484.Signed
open Q484.JointCrystal Module WeierstrassCurve.Affine
open scoped TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    {W : WeierstrassCurve.Affine ℤ}
    (e : BernardiRationalPoints W ≃+ Wq.Point)
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)

theorem windowBernardiIndependent {G : Type} [AddCommGroup G]
    (j : BernardiRationalPoints W →+ G) (hj : Function.Injective j) (d : ℕ) (hd : 0 < d) :
    LinearIndependent ℤ (fun i => d • j (windowBernardiLift Wq e i)) := by
  let b := (mordell_basis Wq.Point (mordell_basis_lifts Wq.Point).choose
    (mordell_basis_lifts Wq.Point).choose_spec.choose
    (mordell_basis_lifts Wq.Point).choose_spec.choose_spec).choose
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he : ∑ k, c k • d • windowBernardiLift Wq e k = 0 := by
    apply hj
    simpa only [map_sum, map_zsmul, map_nsmul, map_zero] using
      (show j (∑ k, c k • d • windowBernardiLift Wq e k) = j 0 by
        rw [map_sum, map_zero]; simp only [map_zsmul, map_nsmul]; exact hc)
  have h := congrArg (windowBernardiIncl Wq e) he
  have hrep : ∀ k, windowBernardiIncl Wq e (windowBernardiLift Wq e k) = b k :=
    windowBernardiRep Wq e
  have hl : ∑ k, ((c k : ℚ) * (d : ℚ)) • b k = 0 := by
    simpa only [map_sum, map_zsmul, map_nsmul, map_zero, hrep, mul_smul,
      Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] using h
  have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ hl i
  exact_mod_cast (mul_eq_zero.mp hi).resolve_right (Nat.cast_ne_zero.mpr hd.ne')

theorem windowBernardiBaseIndependent (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (d : ℕ) (hd : 0 < d) :
    LinearIndependent ℤ (fun i => d • Point.map (W' := W) (IsScalarTower.toAlgHom ℤ ℚ K)
      (windowBernardiLift Wq e i)) :=
  windowBernardiIndependent Wq e _ (Point.map_injective (W' := W)
    (IsScalarTower.toAlgHom ℤ ℚ K)) d hd

#print axioms windowBernardiBaseIndependent
end Q484.Signed
