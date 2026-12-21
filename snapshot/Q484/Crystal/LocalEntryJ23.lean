import Q484.Crystal.LocalJ23

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localEntryJ23 {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    (S : Subfield K) (ρ : D →ₐ[ℚ] Frame K) (j : D) (a : K)
    (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0]) :
    ρ j 0 1 ∈ S ↔ a^2 ∈ S := by
  rw [hJ]
  rfl

theorem localEntryJFour23 {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    (S : Subfield K) (ρ : D →ₐ[ℚ] Frame K) (d j : D) (w a : K)
    (hD : ρ d = !![w,0;0,-w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (hw : w ∈ S) (hj : ρ j 0 1 ∈ S) (i : Fin 4) (r s : Fin 2) :
    ρ (firstQuotientArrow d j i) r s ∈ S :=
  localJ23 S ρ d j w a hD hJ hw ((localEntryJ23 S ρ j a hJ).mp hj) i r s

#print axioms localEntryJ23
#print axioms localEntryJFour23
end Q484.Crystal.NeroFirstCopy
