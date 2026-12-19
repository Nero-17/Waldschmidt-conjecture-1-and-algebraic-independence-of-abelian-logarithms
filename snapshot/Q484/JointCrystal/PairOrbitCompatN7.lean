import Q484.JointCrystal.PairOrbitDualN7

namespace Q484.JointCrystal
open Matrix

theorem pairOrbitCompatN7 {d N : ℕ} [NeZero N] {ι G K : Type} [Field K]
    (ζ : Kˣ) (κ : (ZMod N)ˣ) (root : (ζ : K) ^ N = 1)
    (label : G ≃ (Fin d → ZMod N)) (π : Equiv.Perm G)
    (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (phase : ι → G → Fin d → ZMod N)
    (hπ : ∀ y, label (π y) = (↑R : Matrix (Fin d) (Fin d) (ZMod N)) *ᵥ label y)
    (hphase : ∀ r b, phase r b =
      (κ.val • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))ᵀ) *ᵥ label b) :
    ∀ r b y, (ζ : K) ^ (dotProduct (phase r b) (label (π y))).val =
      ((ζ : K) ^ κ.val.val) ^ (dotProduct (label b) (label y)).val := by
  intro r b y
  have h : dotProduct (phase r b) (label (π y)) =
      ((κ.val.val * (dotProduct (label b) (label y)).val : ℕ) : ZMod N) := by
    rw [hphase, hπ, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simpa only [ZMod.natCast_zmod_val] using pairOrbitDualN7 R κ.val.val (label b) (label y)
  rw [h, ZMod.val_natCast, ← pow_mul]
  generalize κ.val.val * (dotProduct (label b) (label y)).val = n
  symm
  calc
    (ζ : K) ^ n = (ζ : K) ^ (n % N + N * (n / N)) :=
      congrArg (fun t : ℕ => (ζ : K) ^ t) (Nat.mod_add_div n N).symm
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]

#print axioms pairOrbitCompatN7
end Q484.JointCrystal
