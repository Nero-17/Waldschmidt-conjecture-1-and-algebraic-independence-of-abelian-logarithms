import Q484.HeightFull.OrbitCoverColumn
namespace Q484.Height
noncomputable section
variable {F : Type} [Field F] {N : ℕ} [NeZero N]
theorem chosenGeneratorRoot (σ : F →+* ℂ)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hr : σ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ] (a : ZMod N) :
    σ ((root a).val.toMul : F) =
      algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm a).val.toMul : L) := by
  have h : root a = a.val • root 1 := by
    rw [← map_nsmul, nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [h,orbit_root_coordinate]
  change σ (((root 1).val.toMul ^ a.val : Fˣ) : F) = _
  rw [Units.val_pow_eq_pow_val,map_pow,hr,Complex.exp_nat_mul]

#print axioms chosenGeneratorRoot
end
end Q484.Height
