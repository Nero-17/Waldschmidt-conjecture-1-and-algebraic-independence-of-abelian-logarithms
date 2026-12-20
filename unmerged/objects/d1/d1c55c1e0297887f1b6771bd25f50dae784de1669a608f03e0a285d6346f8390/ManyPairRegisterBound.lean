import Q484.PositiveSection.RegisterPhysicalBound
import Q484.JointCrystal.ManyBoxBasis
namespace Q484.JointCrystal
open Filter Q484.PositiveSection Q484.Scales

theorem manyPairRegisterBound {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ) :
    ∀ᶠ m : ℕ in atTop, 0 < d ∧ 1 ≤ m ∧ 2 ≤ smoothR m ∧
      ∃ B : ℝ, RegisterBound d dPhys m B ∧ ∀ i j, ‖manyBoxBasis h u₀ v₀ i j‖ ≤ B := by
  let M := manyBoxBasis h u₀ v₀
  obtain ⟨B,hB⟩ := (Set.finite_range (fun p : Fin d × Fin d => ‖M p.1 p.2‖)).bddAbove
  have hM (i j : Fin d) : ‖M i j‖ ≤ max 1 B :=
    (hB (Set.mem_range_self (i,j))).trans (le_max_right _ _)
  have hd : 0 < d := Fin.pos (h.symm (none,0,0))
  filter_upwards [registerPhysicalBound d (by omega : 4 < dPhys) (le_max_left (1:ℝ) B),
    eventually_ge_atTop 1,smooth_top.eventually (eventually_ge_atTop 2)] with m reg hm hrm
  exact ⟨hd,hm,hrm,max 1 B,reg,hM⟩
#print axioms manyPairRegisterBound
end Q484.JointCrystal
