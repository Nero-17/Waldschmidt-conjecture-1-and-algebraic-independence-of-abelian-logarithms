import Q484.JointCrystal.Entry75ZeroDerivative
import Q484.JointCrystal.Entry75Reference
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 2000000

theorem entry75QuasiDerivative {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (count : Set.Countable {z | exp z = 0}) (closed : IsClosed {z | exp z = 0})
    (t a b : ℂ) (ht : t ≠ 0) (ζ X : ℂ → ℂ) (r : G → ℂ)
    (dz : ∀ z, exp z ≠ 0 → HasDerivAt ζ (-X z) z)
    (dr : ∀ z, exp z ≠ 0 → exp (t*z) ≠ 0 →
      HasDerivAt (fun w => r (exp w)) (-t*X (t*z) - a + b*X z) z) :
    ∃ error : G → ℂ, ∀ z, exp z ≠ 0 → exp (t*z) ≠ 0 →
      ζ (t*z) = a*z + b*ζ z + error (exp z) := by
  apply entry75QuasiPrimitive exp count closed t a b ht ζ r
  intro z hz htz
  have d := (((dz _ htz).comp z ((hasDerivAt_id' z).const_mul t)).sub
    (((hasDerivAt_id' z).const_mul a).add ((dz z hz).const_mul b))).sub (dr z hz htz)
  convert d using 1 <;> first | rfl | ring

theorem entry75ShortExact {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (G : Module.End F (transportH1 E)) (act : transportCohomRealizes E E u G)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12)) :
    let ω := transportGenericForm E.toAffine (1,0)
    let η := transportGenericForm E.toAffine (-(E.b₂/12),1)
    ∃ x, pdPull u η - (A 1 0 • ω + A 1 1 • η) = D F E.toAffine.FunctionField x := by
  intro ω η
  obtain ⟨_,row⟩ := shortRows75 (traceTransportBasis E.toAffine).equiv G (E.b₂/12) A eq
  obtain ⟨x,hx⟩ := act (-(E.b₂/12),1)
  refine ⟨x,?_⟩
  rw [row,map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at hx
  unfold ω η transportGenericForm
  unfold transportGenericForm at hx
  simpa only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Prod.fst_add,Prod.smul_fst,LinearMap.map_smul_of_tower] using hx

#print axioms entry75ShortExact
#print axioms entry75QuasiDerivative
end Q484.JointCrystal




