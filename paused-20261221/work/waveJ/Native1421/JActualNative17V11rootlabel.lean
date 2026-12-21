import Mathlib
namespace Q484.Native1421
variable {K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K}
noncomputable def rootLabel (ζ : K) (a : ZMod N) : K := ζ ^ a.val

theorem rootLabel_natCast (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    rootLabel ζ (m : ZMod N) = ζ ^ m := by
  unfold rootLabel
  rw [ZMod.val_natCast]
  calc
    ζ ^ (m % N) = ζ ^ (m % N) * (ζ ^ N) ^ (m / N) := by
      rw [hζ.pow_eq_one, one_pow, mul_one]
    _ = ζ ^ (m % N + N * (m / N)) := by rw [pow_add,pow_mul]
    _ = ζ ^ m := by rw [Nat.mod_add_div]

theorem rootLabel_add (hζ : IsPrimitiveRoot ζ N) (a b : ZMod N) :
    rootLabel ζ (a + b) = rootLabel ζ a * rootLabel ζ b := by
  have he : ((a.val + b.val : ℕ) : ZMod N) = a + b := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← he,rootLabel_natCast hζ,pow_add]
  rfl

@[simp] theorem rootLabel_zero (ζ : K) : rootLabel ζ (0 : ZMod N) = 1 := by
  simp [rootLabel]

theorem rootLabel_neg (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) :
    rootLabel ζ (-a) = (rootLabel ζ a)⁻¹ := by
  have hz : ζ ≠ 0 := by
    intro he
    have h := hζ.pow_eq_one
    rw [he,zero_pow (NeZero.ne N)] at h
    exact zero_ne_one h
  have hn : rootLabel ζ a ≠ 0 := pow_ne_zero _ hz
  apply mul_right_cancel₀ hn
  rw [← rootLabel_add hζ,neg_add_cancel,rootLabel_zero,inv_mul_cancel₀ hn]

theorem rootLabel_nat_mul (hζ : IsPrimitiveRoot ζ N) (m : ℕ) (δ : ZMod N) :
    rootLabel ζ ((m : ZMod N) * δ) = rootLabel ζ δ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,rootLabel_add hζ,ih,pow_succ]

theorem rootLabel_int_mul (hζ : IsPrimitiveRoot ζ N) (m : ℤ) (δ : ZMod N) :
    rootLabel ζ ((m : ZMod N) * δ) = rootLabel ζ δ ^ m := by
  cases m with
  | ofNat m => simpa using rootLabel_nat_mul hζ m δ
  | negSucc m =>
    change rootLabel ζ (((-((m+1 : ℕ) : ℤ) : ℤ) : ZMod N) * δ) =
      rootLabel ζ δ ^ (-((m+1 : ℕ) : ℤ))
    rw [Int.cast_neg,Int.cast_natCast,neg_mul,rootLabel_neg hζ,
      rootLabel_nat_mul hζ,zpow_neg,zpow_natCast]

theorem rootLabel_coordinate_relabel {I : Type*} (hζ : IsPrimitiveRoot ζ N)
    (ξ : I → K) (hξ : ∀ i, ξ i ^ N = 1) :
    ∃ δ : I → ZMod N, (∀ i, rootLabel ζ (δ i) = ξ i) ∧
      ∀ (m : ℤ) (T : I → ZMod N) (i : I),
        rootLabel ζ ((T + (m : ZMod N) • δ) i) = rootLabel ζ (T i) * ξ i ^ m := by
  classical
  have hex (i : I) : ∃ a : ZMod N, rootLabel ζ a = ξ i := by
    obtain ⟨j, _, he⟩ := hζ.eq_pow_of_pow_eq_one (hξ i)
    refine ⟨(j : ZMod N),?_⟩
    rw [rootLabel_natCast hζ]
    first | exact he | exact he.symm
  choose δ hd using hex
  refine ⟨δ,hd,?_⟩
  intro m T i
  change rootLabel ζ (T i + (m : ZMod N) * δ i) = rootLabel ζ (T i) * ξ i ^ m
  rw [rootLabel_add hζ,rootLabel_int_mul hζ,hd i]

#print axioms rootLabel_coordinate_relabel
end Q484.Native1421
