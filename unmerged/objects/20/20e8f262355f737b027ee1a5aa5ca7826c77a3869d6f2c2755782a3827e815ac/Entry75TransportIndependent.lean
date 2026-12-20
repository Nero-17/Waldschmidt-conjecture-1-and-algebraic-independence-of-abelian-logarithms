import Q484.CrystalFull.TransportShortGraph

namespace Q484.JointCrystal
open Q484.Crystal
variable {F K : Type*} [Field F] [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

theorem entry75TransportIndependent (A A' B B' C : Mat)
    (hc : C.det = 1) (bridge : B = C * B') (ref : C⁻¹ * A * C = A') :
    B⁻¹ * A * B = B'⁻¹ * A' * B' := by
  have hu : IsUnit C.det := hc.symm ▸ isUnit_one
  by_cases hb : IsUnit B'.det
  · have comm : C * A' = A * C := by
      rw [← ref, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
    exact (transport_short_graph_square B' C B A A' bridge.symm comm
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu) ((Matrix.isUnit_iff_isUnit_det _).mpr hb)).symm
  · have hn : ¬ IsUnit B.det := by rwa [bridge,Matrix.det_mul,hc,one_mul]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn,Matrix.nonsing_inv_apply_not_isUnit _ hb]
    simp

theorem entry75TransportIndependentMap (ι : F →+* K)
    (A A' : Matrix (Fin 2) (Fin 2) F) (B B' C : Mat)
    (hc : C.det = 1) (bridge : B = C * B') (ref : C⁻¹ * A.map ι * C = A'.map ι) :
    B⁻¹ * A.map ι * B = B'⁻¹ * A'.map ι * B' :=
  entry75TransportIndependent _ _ _ _ _ hc bridge ref

noncomputable def entry75TransportHom (ι : F →+* K) (B : Mat) (hb : IsUnit B.det) :
    Matrix (Fin 2) (Fin 2) F →+* Mat where
  toFun A := B⁻¹ * ι.mapMatrix A * B
  map_one' := by rw [map_one,mul_one,Matrix.nonsing_inv_mul _ hb]
  map_zero' := by rw [map_zero,mul_zero,zero_mul]
  map_add' A A' := by rw [map_add,mul_add,add_mul]
  map_mul' A A' := by
    rw [map_mul]
    simp only [← mul_assoc]
    rw [mul_assoc _ B B⁻¹,Matrix.mul_nonsing_inv _ hb,mul_one]

theorem entry75TransportHom_apply (ι : F →+* K) (B : Mat) (hb : IsUnit B.det)
    (A : Matrix (Fin 2) (Fin 2) F) :
    entry75TransportHom ι B hb A = B⁻¹ * A.map ι * B := rfl

#print axioms entry75TransportIndependentMap
#print axioms entry75TransportHom
end Q484.JointCrystal

