import Q484.HeightFull.SigmaCube
import Q484.HeightFull.DivisionDistributionPeriod

namespace Q484.Height
noncomputable section
variable {G C : Type} [AddCommGroup G] [AddCommGroup C]
    {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (periods : SigmaPeriods S Λ quasi)
    (fund : ∃ D : Set ℂ, IsCompact D ∧ ∀ w, ∃ z ∈ D, ∃ a, w = z + Λ a)
    (u : ℂ →+ C) (π : G →+ C)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (log : G → ℂ) (law : ∀ y, u (log y) = π y)
    (q : ℂ) (value : G → ℂ → ℂ)
    (shift : ∀ y z, u z = π y → ∀ a, value y (z + Λ a) =
      value y z * Complex.exp (-(quasi a*q)))

include fund in
theorem rigid_multiplier_one (D : ℂ → ℂ → ℂ) (smooth : ∀ v, Differentiable ℂ (fun z => D z v))
    (per : ∀ z v a, D (z + Λ a) v = D z v) (axis : ∀ v, D 0 v = 1) :
    ∀ z v, D z v = 1 := by
  obtain ⟨K,hK,cover⟩ := fund
  intro z v
  have hb : Bornology.IsBounded (Set.range (fun w => D w v)) := by
    apply (hK.image (smooth v).continuous).isBounded.subset
    rintro _ ⟨w,rfl⟩
    obtain ⟨t,ht,a,rfl⟩ := cover w
    exact ⟨t,ht,(per t v a).symm⟩
  exact ((smooth v).apply_eq_apply_of_bounded hb z 0).trans (axis v)

def rigidCoeff (S : ℂ → ℂ) (y : G) := value y (log y) / sigmaInverse S (log y) q

include periods exactness law shift in
theorem rigidCoeff_value (y : G) (z : ℂ) (hz : u z = π y) :
    rigidCoeff log q value S y * sigmaInverse S z q = value y z := by
  obtain ⟨a,ha⟩ := (exactness (z-log y)).mp (by rw [map_sub,hz,law,sub_self])
  have nz : sigmaInverse S (log y) q ≠ 0 :=
    div_ne_zero (mul_ne_zero (periods.nz _) (periods.nz _)) (periods.nz _)
  rw [show z = log y + Λ a by rw [ha,add_sub_cancel],periods.left,shift y _ (law y),
    ← mul_assoc,rigidCoeff,div_mul_cancel₀ _ nz]

include periods exactness law shift fund in
theorem rigidCoeff_cube (D : ℂ → ℂ → ℂ) (smooth : ∀ v, Differentiable ℂ (fun z => D z v))
    (per : ∀ z v a, D (z + Λ a) v = D z v) (axis : ∀ v, D 0 v = 1)
    (mul : ∀ y x z v, u z = π y → u v = π x →
      value (y+x) (z+v) = value y z * value x v * D z v) (c : ℂ) (y x : G) :
    rigidCoeff log q value S (y+x) =
      rigidCoeff log q value S y * rigidCoeff log q value S x *
        cubeValue (sigmaLead (thetaRigid c S)) (log y) (log x) q := by
  have coord := rigidCoeff_value periods u π exactness log law q value shift
  have nz : sigmaInverse S (log y+log x) q ≠ 0 :=
    div_ne_zero (mul_ne_zero (periods.nz _) (periods.nz _)) (periods.nz _)
  rw [cubeValue_sigma periods,sigmaMultiply,← mul_div_assoc]
  apply (eq_div_iff nz).mpr
  rw [coord (y+x) _ (by rw [map_add,law,law,map_add]),mul y x _ _ (law y) (law x),
    rigid_multiplier_one fund D smooth per axis,mul_one,mul_mul_mul_comm
      (rigidCoeff log q value S y) (rigidCoeff log q value S x),coord y _ (law y),coord x _ (law x)]

#print axioms rigidCoeff_cube
end
end Q484.Height
