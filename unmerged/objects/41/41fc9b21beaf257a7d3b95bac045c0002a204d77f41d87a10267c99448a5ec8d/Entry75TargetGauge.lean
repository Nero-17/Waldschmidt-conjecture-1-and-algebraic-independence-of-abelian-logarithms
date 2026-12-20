import Q484.JointCrystal.Entry75TransportIndependent

namespace Q484.JointCrystal
variable {F K : Type*} [Field F] [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2)

theorem entry75TargetGauge (ι : F →+* K) (w : Fˣ) (P Q : Mat F) (G : Mat K)
    (h : P * !![(w:F),0;0,(↑w⁻¹:F)] = !![(w:F),0;0,(↑w⁻¹:F)] * Q) (hg : G.det = 1) :
    let Bp := (!![(↑w⁻¹:F),0;0,(w:F)] : Mat F).map ι * G
    Bp.det = 1 ∧ Bp⁻¹ * Q.map ι * Bp = G⁻¹ * P.map ι * G := by
  let C : Mat F := !![(↑w⁻¹:F),0;0,(w:F)]
  let D : Mat F := !![(w:F),0;0,(↑w⁻¹:F)]
  have cd : C * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,D,Matrix.mul_apply,Fin.sum_univ_two]
  have dc : D * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,D,Matrix.mul_apply,Fin.sum_univ_two]
  have hc : (C.map ι).det = 1 := by
    change (ι.mapMatrix C).det = 1
    rw [← ι.map_det]
    simp [C,Matrix.det_fin_two]
  have hi : (C.map ι)⁻¹ = D.map ι := by
    apply Matrix.inv_eq_right_inv
    change ι.mapMatrix C * ι.mapMatrix D = 1
    rw [← map_mul,cd,map_one]
  change P * D = D * Q at h
  have ref : (C.map ι)⁻¹ * Q.map ι * C.map ι = P.map ι := by
    rw [hi]
    change ι.mapMatrix D * ι.mapMatrix Q * ι.mapMatrix C = ι.mapMatrix P
    rw [← map_mul,← map_mul,← h,mul_assoc,dc,mul_one]
  change (C.map ι * G).det = 1 ∧ _
  exact ⟨by rw [Matrix.det_mul,hg,mul_one]; exact hc,
    entry75TransportIndependentMap ι Q P _ G (C.map ι) hc rfl ref⟩

#print axioms entry75TargetGauge
end Q484.JointCrystal

