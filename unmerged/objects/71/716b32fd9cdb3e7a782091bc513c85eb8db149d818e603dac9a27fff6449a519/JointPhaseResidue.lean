import Q484.Smooth.GlobalRelabel
import Q484.JointCrystal.CurveBoxDual

namespace Q484.CrystalFull
open Q484.Compression Q484.JointCrystal Q484.Smooth

theorem joint_phase_residue {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Field K] {d N : ℕ} [NeZero N]
    (κ : (ZMod N)ˣ) (T : Matrix (Fin d) (Fin d) (ZMod N)) (hT : IsUnit T)
    (ζ : K) (hζ : ζ^N = 1) (s : ℤ)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (x : α × β → Multiplicative (Fin d → ZMod N)) :
    ((ζ ^ (κ⁻¹).val.val)^s) ^
      (globalResidue (globalRelabel κ T l) (fun r => curveBoxDual T hT κ (x r))).val =
    (ζ^s) ^ (globalResidue l (fun r => (x r).toAdd)).val := by
  have he (n : ℕ) : ζ ^ (n % N) = ζ ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hζ, one_pow, mul_one]
  have hu : (ζ ^ (κ⁻¹).val.val) ^ κ.val.val = ζ := by
    rw [← pow_mul,← he,← ZMod.val_mul, Units.inv_mul]
    rw [← Nat.cast_one (R := ZMod N), ZMod.val_natCast, he, pow_one]
  have hs : ((ζ ^ (κ⁻¹).val.val)^s)^N = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← pow_mul,
      mul_comm, pow_mul,hζ,one_pow,one_zpow]
  rw [globalResidue_relabel_pow κ T l _ hs (fun r => (x r).toAdd) _
    (fun r j => curveBoxDual_matrix T hT κ (x r) j)]
  have hv : ((ζ ^ (κ⁻¹).val.val)^s)^κ.val.val = ζ^s := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hu]
  rw [hv]

end Q484.CrystalFull

