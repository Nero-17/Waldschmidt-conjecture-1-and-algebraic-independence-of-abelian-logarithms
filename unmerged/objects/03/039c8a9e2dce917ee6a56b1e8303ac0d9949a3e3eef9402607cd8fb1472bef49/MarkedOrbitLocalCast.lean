import Q484.HeightFull.MarkedOrbitLocalInput

namespace Q484.HeightFull
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

def orbitUnitCast (F : Type*) [Field F] [CharZero F] (u : ℚˣ) : Fˣ :=
  Units.mk0 ((u : ℚ) : F) (Rat.cast_ne_zero.mpr u.ne_zero)

@[simp] theorem orbitUnitCast_val (u : ℚˣ) :
    (orbitUnitCast K u : K) = ((u : ℚ) : K) := rfl

theorem orbitUnitCast_map (f : K →+* L) (g : ℚ_[p] →+* L) (u : ℚˣ) :
    f (orbitUnitCast K u : K) = g ((u : ℚ) : ℚ_[p]) := by
  simp only [orbitUnitCast_val, map_ratCast]

theorem orbitUnitCast_mul (f : K →+* L) (g : ℚ_[p] →+* L) (S D : ℚˣ) :
    f (orbitUnitCast K S : K) * f (orbitUnitCast K D : K) =
      g (((S : ℚ) * (D : ℚ) : ℚ) : ℚ_[p]) := by
  rw [Rat.cast_mul, map_mul, orbitUnitCast_map f g S, orbitUnitCast_map f g D]

#print axioms orbitUnitCast_map
#print axioms orbitUnitCast_mul
end
end Q484.HeightFull
