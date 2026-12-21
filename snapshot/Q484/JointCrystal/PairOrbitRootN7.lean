import Q484.JointCrystal.PairOrbitShiftN7

namespace Q484.JointCrystal

theorem pairOrbitRootN7 {G K F : Type} [Group G] [Field K] [Field F] [Algebra K F]
    {N : ℕ} [NeZero N] (σ : F ≃ₐ[K] F) (χ χ' : G → G →* Fˣ)
    (T R : G → G) (ζ : F) (c : ℕ) (root : ζ ^ N = 1) (cycl : σ ζ = ζ ^ c)
    (B B' : G → G → ZMod N)
    (left : ∀ a b, (χ a b : F) = ζ ^ (B a b).val)
    (right : ∀ a b, (χ' a b : F) = ζ ^ (B' a b).val)
    (compat : ∀ a b, B' (T a) (R b) = (c : ZMod N) * B a b) :
    ∀ a b, σ (χ a b : F) = (χ' (T a) (R b) : F) := by
  intro a b
  have h : B' (T a) (R b) = ((c * (B a b).val : ℕ) : ZMod N) := by
    rw [compat, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [left, right, map_pow, cycl, ← pow_mul, h, ZMod.val_natCast]
  generalize c * (B a b).val = n
  calc
    ζ ^ n = ζ ^ (n % N + N * (n / N)) :=
      congrArg (fun t : ℕ => ζ ^ t) (Nat.mod_add_div n N).symm
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]

#print axioms pairOrbitRootN7
end Q484.JointCrystal
