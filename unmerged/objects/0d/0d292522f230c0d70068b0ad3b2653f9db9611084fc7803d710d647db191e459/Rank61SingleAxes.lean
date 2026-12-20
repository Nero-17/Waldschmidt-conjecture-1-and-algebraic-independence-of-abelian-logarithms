import Q484.HeightFull.SameCurveAugment
import Q484.HeightFull.ChosenGeneratorRegion
import Q484.HeightFull.ChosenScaledGeometry
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J F : Type} [Field F] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d D : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type}
theorem rank61SingleAxes (e : Fin d ≃ SingleCol I J) (f : Fin D ≃ Col I J) (φ : F →+* ℂ)
    (n : ℕ) (hn : n ≠ 0) (h : φ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b) :
    let A := chosenGeneratorForms (H:=K) f φ (n:F) h Ω U hτ
    let π := fun j => e.symm (collapseCol (f j))
    ∀ i, ∃ a b : Fin d, a ≠ b ∧ ∃ c : ℝ, 1 ≤ |c| ∧
      A.z i (Pi.single a 1 ∘ π) = c • P.a ∧ A.z i (Pi.single b 1 ∘ π) = c • P.b := by
  intro A π i
  let a := f.symm (chosenAxis i 0)
  let b := f.symm (chosenAxis i 1)
  have hab : π a ≠ π b := by
    simp only [π,a,b,Equiv.apply_symm_apply]
    apply e.symm.injective.ne
    rcases i with i|i|i <;> simp [chosenAxis,collapseCol]
  have hx : ∃ c : ℝ, 1 ≤ |c| ∧ ∀ x : Fin D → ℂ,
      A.z i x = (Ω ((c:ℂ) • (x a,x b))).1 := by
    rcases i with i|i|i
    · refine ⟨-(n:ℝ), ?_, ?_⟩
      · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      · intro x
        change (Ω (-(φ (n:F)) * x a,-(φ (n:F)) * x b)).1 = _
        rw [map_natCast,Complex.ofReal_neg,Complex.ofReal_natCast]
        rfl
    · exact ⟨1,by simp,fun x => by rw [Complex.ofReal_one,one_smul]; rfl⟩
    · exact ⟨1,by simp,fun x => by rw [Complex.ofReal_one,one_smul]; rfl⟩
  obtain ⟨c,hc,hx⟩ := hx
  refine ⟨π a,π b,hab,c,hc,?_ ,?_⟩
  · rw [hx,map_smul]
    simp [Function.comp_apply,Pi.single_apply,hab,hab.symm,ha,Complex.real_smul]
  · rw [hx,map_smul]
    simp [Function.comp_apply,Pi.single_apply,hab,hab.symm,hb,Complex.real_smul]
#print axioms rank61SingleAxes
end
end Q484.HeightGrid

