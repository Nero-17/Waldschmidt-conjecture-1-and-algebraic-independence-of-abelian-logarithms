import Q484.Unnumbered.OrdinaryCommute23

namespace Q484.CrystalFull
open Matrix

theorem transportTaylorCM39 {K : Type*} [Field K]
    (T D P R : Matrix (Fin 2) (Fin 2) K) (hp : IsUnit P) (hr : IsUnit R)
    (comm : T * D = D * T) (b : Fin 2 → K) (hb : Function.Injective b)
    (cm : R * (P⁻¹ * D * P) = diagonal b * R) :
    let C := P⁻¹ * T * P
    let M := P⁻¹ * D * P
    C * M = M * C ∧ ∃ a : Fin 2 → K,
      R * C = diagonal a * R ∧ C * R⁻¹ = R⁻¹ * diagonal a := by
  intro C M
  have cancel := mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hp)
  have prod (X Y : Matrix (Fin 2) (Fin 2) K) :
      P⁻¹ * X * P * (P⁻¹ * Y * P) = P⁻¹ * (X * Y) * P := by
    calc
      _ = P⁻¹ * X * (P * P⁻¹) * Y * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [cancel, mul_one, Matrix.mul_assoc P⁻¹ X Y]
  have h : C * M = M * C := (prod T D).trans
    ((congrArg (fun X => P⁻¹ * X * P) comm).trans (prod D T).symm)
  obtain ⟨a,ha⟩ := Q484.Unnumbered.ordinaryCommute23 R C M hr b hb cm h
  refine ⟨h,a,ha,?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det R).mp hr
  calc
    C * R⁻¹ = R⁻¹ * (R * C) * R⁻¹ := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul R hd, one_mul]
    _ = R⁻¹ * diagonal a := by
      rw [ha, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv R hd, mul_one]

#print axioms transportTaylorCM39
end Q484.CrystalFull
