import Q484.HeightComplex.BadPeriods
import Q484.Crystal.Columns

namespace Q484.Height
open Q484.Crystal
open scoped Classical
noncomputable section

variable {d N : ℕ} [NeZero N]
local notation "Grid" => Multiplicative (Fin d → ZMod N)

private def splitPeriodPair (a b : Fin d) (hab : a ≠ b) (N : ℕ) [NeZero N] :
    Multiplicative (Fin d → ZMod N) ≃
      ({j : Fin d // j ≠ a ∧ j ≠ b} → ZMod N) × (Fin N × Fin N) where
  toFun x := (fun j => x.toAdd j.val, ⟨(x.toAdd a).val, ZMod.val_lt _⟩,
    ⟨(x.toAdd b).val, ZMod.val_lt _⟩)
  invFun y := Multiplicative.ofAdd fun j =>
    if ha : j = a then (y.2.1.val : ZMod N) else
    if hb : j = b then (y.2.2.val : ZMod N) else y.1 ⟨j, ha, hb⟩
  left_inv x := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd x.toAdd
    apply congrArg Multiplicative.ofAdd
    funext j
    by_cases h : j = a
    · subst j
      simp
    by_cases k : j = b
    · subst j
      simp [h]
    simp [h,k]
  right_inv y := by
    apply Prod.ext
    · funext j
      simp [j.property.1, j.property.2]
    · apply Prod.ext
      · apply Fin.ext
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt y.2.1.isLt]
      · apply Fin.ext
        simp [Ne.symm hab, ZMod.val_natCast, Nat.mod_eq_of_lt y.2.2.isLt]

/-- The marked coordinates are x b plus the two period digits. The
numerator is retained among the fixed coordinates of every fibre. -/
theorem bad_marked_disc {I J : Type} (idx : Fin d ≃ Col I J) (i : I)
    (b ω₁ ω₂ p : ℂ) (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (hc : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C) :
    ∃ s : Finset Grid, (s.card : ℝ) ≤ (16*C*ε + (N : ℝ)⁻¹)^2 * Fintype.card Grid ∧
      ∀ x : Grid, dist ((((x.toAdd (idx.symm .scalar)).val : ℝ)/N) • b +
        (((x.toAdd (idx.symm (.log i 0))).val : ℝ)/N) • ω₁ +
        (((x.toAdd (idx.symm (.log i 1))).val : ℝ)/N) • ω₂) p ≤ 8*ε → x ∈ s := by
  let a := idx.symm (.log i 0)
  let a' := idx.symm (.log i 1)
  have haa : a ≠ a' := by
    intro h
    have h' := idx.symm.injective h
    simp at h'
  let k : {j : Fin d // j ≠ a ∧ j ≠ a'} :=
    ⟨idx.symm .scalar, (fun h => by cases idx.symm.injective h),
      (fun h => by cases idx.symm.injective h)⟩
  exact bad_period_disc (NeZero.pos N) (splitPeriodPair a a' haa N)
    (fun y => (((y k).val : ℝ)/N) • b) ω₁ ω₂ p u v hu hu' hv hv' hc hε cu cv

end
end Q484.Height
