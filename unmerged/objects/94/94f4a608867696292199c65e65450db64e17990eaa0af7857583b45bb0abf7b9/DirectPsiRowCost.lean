import Q484.Local.LiftEnvelope
import Q484.Smooth.Principal

namespace Q484.Signed.Direct
open NumberField Q484.Local Q484.Smooth
open scoped NumberField

theorem psiRowCost_const (F : Type) [Field F] [NumberField F] (s : ℝ) :
    coefficientCost (K:=F) ∅ (fun _ => 0) (fun _ => s) = s := by
  rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
    infinite_weight_normalized, one_mul]

theorem psiRowCost_rat {I : Type} [Fintype I] (c : I → ℚ) :
    ∃ Z₁ L : ℝ, 0 ≤ Z₁ ∧ 1 ≤ L ∧ ∀ (F : Type) [Field F] [NumberField F],
      jointEnvelope (K:=F) (fun a => ∃ i, (c i : F) = a) Z₁ ∧
      ∀ (v : InfinitePlace F) i, ‖v.embedding (c i : F)‖ ≤ L := by
  classical
  let D := ∏ i, (c i).den
  let M := ∑ i, ‖(c i : ℂ)‖
  have hd : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
  have hm (i : I) : ‖(c i : ℂ)‖ ≤ M :=
    Finset.single_le_sum (f:=fun j => ‖(c j : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine ⟨Real.log D + Real.log (max 1 M),max 1 M,
    add_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_nonneg (le_max_left _ _)),
    le_max_left _ _,?_⟩
  intro F _ _
  constructor
  · refine principal_joint_envelope _ D hd.ne' M ?_ ?_
    · rintro _ ⟨i,rfl⟩
      apply idealClears_natCast
      obtain ⟨k,hk⟩ : (c i).den ∣ D :=
        Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
      have he : (D:F) * (c i : F) = ((c i).num : F) * (k:F) := by
        rw [hk,Nat.cast_mul,Rat.cast_def]
        have hne : ((c i).den : F) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_pos.ne'
        field_simp
      rw [he]
      exact (isIntegral_intCast _).mul (isIntegral_natCast _)
    · rintro _ ⟨i,rfl⟩ σ
      rw [map_ratCast]
      exact hm i
  · intro v i
    rw [map_ratCast]
    exact (hm i).trans (le_max_right _ _)

#print axioms psiRowCost_const
#print axioms psiRowCost_rat
end Q484.Signed.Direct
