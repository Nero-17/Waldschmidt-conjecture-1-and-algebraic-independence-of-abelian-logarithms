import Q484.Katz.Entry77GridShiftValues
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.FourierCut
noncomputable section
variable {d n : ℕ} [NeZero n]
local notation "Pt" => Multiplicative (Fin (d+1) → ZMod n)

def entry77GridScalarX (M : Type) [Field M] (x : Pt) : M :=
  ((x.toAdd 0).val : M) / (n:M)

variable {M : Type} [Field M]
theorem entry77GridScalarX_spec (h : Fin d ≃ Letter Unit) (U : Frame ℂ)
    (V : Unit → Frame ℂ) (σ : M →+* ℂ) (x : Pt) :
    σ (entry77GridScalarX M x) =
      (periodForms (manyPairIndex h) (manyPairPeriod h U V) (fun _ => false)).x
        (entry77GridArg x) := by
  rw [(entry77FullForms h U V (entry77GridArg x)).1]
  rw [entry77GridScalarX,map_div₀,map_natCast,map_natCast]
  simp only [entry77GridArg,gridPoint,residuePoint,Complex.ofReal_div,Complex.ofReal_natCast]

theorem entry77GridScalarX_bound (σ : M →+* ℂ) (x : Pt) :
    ‖σ (entry77GridScalarX M x)‖ ≤ 1 := by
  rw [entry77GridScalarX,map_div₀,map_natCast,map_natCast,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt (x.toAdd 0)).le) (by positivity)

theorem entry77GridScalarX_integral [CharZero M] (x : Pt) (z : ℕ) (hz : n ∣ z) :
    IsIntegral ℤ ((z:M) * entry77GridScalarX M x) := by
  obtain ⟨a,rfl⟩ := hz
  have hn : (n:M) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [entry77GridScalarX,Nat.cast_mul,mul_comm (n:M),mul_assoc,mul_div_cancel₀ _ hn]
  exact (isIntegral_natCast (R:=ℤ) a).mul (isIntegral_natCast (R:=ℤ) _)
#print axioms entry77GridScalarX_spec
#print axioms entry77GridScalarX_bound
#print axioms entry77GridScalarX_integral
end
end Q484.Katz
