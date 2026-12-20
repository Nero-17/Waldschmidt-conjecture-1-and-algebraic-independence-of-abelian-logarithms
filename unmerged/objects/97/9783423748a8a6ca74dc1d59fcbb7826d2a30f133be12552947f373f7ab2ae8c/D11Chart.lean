import Q484.TenBridge.D11Section
import Q484.TenBridge.D11CubicRing
import Q484.TenBridge.Tangent
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.TenBridge
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm chartAlgebra
set_option maxHeartbeats 1800000
variable (E : AbelianVariety ℚ) (C : RegularChart E.variety E.origin (Fin 1))
local notation "CGerm" => E.variety.left.presheaf.germ C.U (pointSupport E.variety E.origin) C.he
variable (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))

def d11Coord : lieSpace E.variety E.origin →ₗ[ℚ] ℚ × ℚ where
  toFun v := (Lie.eval E.variety E.origin v (CGerm (e (d11Var 0))),
    Lie.eval E.variety E.origin v (CGerm (e (d11Var 1))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem d11ChartDimension (hU : IsAffineOpen C.U)
    (hz : ∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0) :
    Module.finrank ℚ (lieSpace E.variety E.origin) = 1 := by
  let f := fun v => (cubicDualRestriction E C v).comp e.toAlgHom
  have hv (v : lieSpace E.variety E.origin) (i : Fin 2) :
      f v (d11Var i) = TrivSqZeroExt.inr
        (Lie.eval E.variety E.origin v (CGerm (e (d11Var i)))) := by
    apply TrivSqZeroExt.ext
    · exact (cubicDualFst E C v _).trans (hz i)
    · rfl
  apply cubic_tangent_dimension E (d11Coord E C e)
  · intro v w hw
    have he : f v = f w := by
      apply d11_ext
      · rw [hv,hv]
        exact congrArg (TrivSqZeroExt.inr (R := ℚ)) (congrArg Prod.fst hw)
      · rw [hv,hv]
        exact congrArg (TrivSqZeroExt.inr (R := ℚ)) (congrArg Prod.snd hw)
    apply cubicSectionFaithful E C hU
    apply AlgHom.ext
    intro t
    obtain ⟨z,rfl⟩ := e.surjective t
    exact DFunLike.congr_fun he z
  · intro a b
    constructor
    · rintro ⟨v,hv'⟩
      obtain ⟨ha,hb⟩ := Prod.mk.inj (show
        (Lie.eval E.variety E.origin v (CGerm (e (d11Var 0))),
         Lie.eval E.variety E.origin v (CGerm (e (d11Var 1)))) = (a,b) from hv')
      have h := congrArg (f v) d11_equation
      rw [map_sub,map_pow,map_mul,map_pow,hv,hv,ha,hb] at h
      exact h
    · intro h
      obtain ⟨φ,ht,hw⟩ := d11_lift a b h
      have hfst : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp φ =
          (chartEvaluation C E.origin C.he).comp e.toAlgHom := by
        apply d11_ext
        · change (φ (d11Var 0)).fst = chartEvaluation C E.origin C.he (e (d11Var 0))
          rw [ht,hz] <;> rfl
        · change (φ (d11Var 1)).fst = chartEvaluation C E.origin C.he (e (d11Var 1))
          rw [hw,hz] <;> rfl
      have hφ : ∀ t, (φ (e.symm t)).fst = chartEvaluation C E.origin C.he t := by
        intro t
        obtain ⟨z,rfl⟩ := e.surjective t
        rw [e.symm_apply_apply]
        exact DFunLike.congr_fun hfst z
      obtain ⟨v,he⟩ := cubicSectionLift E C hU (φ.comp e.symm.toAlgHom) hφ
      refine ⟨v,Prod.ext ?_ ?_⟩
      · change Lie.eval E.variety E.origin v (CGerm (e (d11Var 0))) = a
        rw [he]
        change (φ (e.symm (e (d11Var 0)))).snd = a
        rw [e.symm_apply_apply,ht] <;> rfl
      · change Lie.eval E.variety E.origin v (CGerm (e (d11Var 1))) = b
        rw [he]
        change (φ (e.symm (e (d11Var 1)))).snd = b
        rw [e.symm_apply_apply,hw] <;> rfl

#print axioms d11ChartDimension
end
end Q484.TenBridge

