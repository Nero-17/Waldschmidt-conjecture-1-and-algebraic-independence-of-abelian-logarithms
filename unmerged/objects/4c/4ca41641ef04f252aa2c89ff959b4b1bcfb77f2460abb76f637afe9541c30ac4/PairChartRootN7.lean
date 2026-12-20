import Q484.JointCrystal.PairChartConjugateN7

namespace Q484.MovingCompare
open Q484.Quant Q484.Local Q484.Readout Q484.Mixed Q484.CompareFull

theorem pairChartRootN7 {N : ℕ} [NeZero N] {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K) (ζ : K) (κ : (ZMod N)ˣ)
    (hstd : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hψ : τ (g ζ) = ZMod.stdAddChar κ.val) :
    g ζ = ζ ^ κ.val.val := by
  apply τ.injective
  change τ (g ζ) = τ (ζ ^ κ.val.val)
  rw [hψ, map_pow, hstd]
  have aux (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
  rw [aux, ZMod.natCast_zmod_val]

#print axioms pairChartRootN7
end Q484.MovingCompare

