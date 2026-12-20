import Q484.JointCrystal.Entry75Reference
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 2200000

theorem entry75QuasiFirst {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (G : Module.End F (transportH1 E)) (act : transportCohomRealizes E E u G)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12))
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0)) :
    A 0 1 = 0 ∧ A 0 0 = t := by
  have hg : transportGenericPull E.toAffine E.toAffine u (1,0) (t • ((1,0) : F × F)) := by
    refine ⟨0,?_⟩
    rw [hol,map_zero]
    unfold transportGenericForm
    simp only [map_smul,Submodule.coe_smul_of_tower,Prod.smul_fst,LinearMap.map_smul_of_tower,sub_self]
  have h := transport_generic_pull_unique E.toAffine E.toAffine u (act (1,0)) hg
  obtain ⟨row,_⟩ := shortRows75 (traceTransportBasis E.toAffine).equiv G (E.b₂/12) A eq
  rw [row,map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
  have ha := congrArg Prod.snd h
  have hb := congrArg Prod.fst h
  simp at ha
  exact ⟨ha,by simpa [ha] using hb⟩

#print axioms entry75QuasiFirst
end Q484.JointCrystal
