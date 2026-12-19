import Q484.TenBridge.D11CartierStalk23
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.TenBridge
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm chartAlgebra
variable (E : AbelianVariety ℚ) (C : RegularChart E.variety E.origin (Fin 1))
local notation "CGerm" => E.variety.left.presheaf.germ C.U (pointSupport E.variety E.origin) C.he

theorem d11SingleOrigin23 (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))
    (hU : IsAffineOpen C.U)
    (ht : chartEvaluation C E.origin C.he (e (d11Var 0)) = 0) :
    (∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0) ∧
    Module.finrank ℚ (lieSpace E.variety E.origin) = 1 ∧
    (CGerm (e (d11Var 0)) ∣ CGerm (e (d11Var 1))) ∧
    ∀ z : Lie.localRing E.variety E.origin, CGerm (e (d11Var 0)) * z = 0 → z = 0 := by
  have hz : ∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0 := by
    intro i
    fin_cases i
    · exact ht
    · change chartEvaluation C E.origin C.he (e (d11Var 1)) = 0
      rw [d11_equation, map_sub, map_pow, map_mul, map_sub, map_pow, map_mul, ht]
      simp
  exact ⟨hz, d11ChartStalk23 E C e hU hz⟩

#print axioms d11SingleOrigin23
end
end Q484.TenBridge
