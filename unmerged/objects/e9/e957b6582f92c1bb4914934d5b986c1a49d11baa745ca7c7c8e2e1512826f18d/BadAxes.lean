import Q484.HeightComplex.BadPeriods
import Q484.HeightComplex.BadOpen

namespace Q484.Height
open scoped Classical
noncomputable section
variable {d N : ℕ} [NeZero N]
private def hpSplitAxes (a b : Fin d) (hab : a ≠ b) (N : ℕ) [NeZero N] :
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
set_option maxHeartbeats 1200000
theorem hp_axis_disc (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (a b : Fin d) (hab : a ≠ b)
    (ω₁ ω₂ p : ℂ) (ha : L (Pi.single a 1) = ω₁) (hb : L (Pi.single b 1) = ω₂)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (hc : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C) :
    ∃ s : Finset (HpGrid d N), (s.card : ℝ) ≤ (16*C*ε + (N : ℝ)⁻¹)^2 * Fintype.card (HpGrid d N) ∧
      ∀ x, dist (L (hpComplexCenter x)) p ≤ 8*ε → x ∈ s := by
  let base := fun (y : {j : Fin d // j ≠ a ∧ j ≠ b} → ZMod N) (j : Fin d) =>
    if h : j ≠ a ∧ j ≠ b then ((((y ⟨j,h⟩).val : ℝ)/N) : ℂ) else 0
  let e := hpSplitAxes a b hab N
  obtain ⟨s,hs,hm⟩ := bad_period_disc (NeZero.pos N) e (fun y => L (base y))
    ω₁ ω₂ p u v hu hu' hv hv' hc hε cu cv
  refine ⟨s,hs,fun x hx => hm x ?_⟩
  have he : hpComplexCenter x = base (e x).1 + hpComplexCenter x a • Pi.single a (1:ℂ) +
      hpComplexCenter x b • Pi.single b (1:ℂ) := by
    funext j
    by_cases ja : j = a
    · subst j
      simp [base, Pi.single_apply, hab]
    by_cases jb : j = b
    · subst j
      simp [base, Pi.single_apply, hab.symm]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, if_neg ja, if_neg jb,
      smul_zero, add_zero, base, dif_pos (And.intro ja jb)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    rfl
  rw [he,map_add,map_add,map_smul,map_smul,ha,hb] at hx
  rw [Complex.real_smul,Complex.real_smul]
  exact hx
#print axioms hp_axis_disc
end
end Q484.Height

