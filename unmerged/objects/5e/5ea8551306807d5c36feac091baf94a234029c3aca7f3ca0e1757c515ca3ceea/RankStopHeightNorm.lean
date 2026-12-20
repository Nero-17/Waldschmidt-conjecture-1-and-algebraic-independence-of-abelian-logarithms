import Q484.SingleCrystal.ChainAbsoluteHeightActual
import Q484.SingleCrystal.ChainOmegaHeight
import Q484.SingleCrystal.ChainAddSubHeight

namespace Q484.HeightFull
open Q484.AddChange WeierstrassCurve.Affine
open scoped Classical

theorem rankStopHeightNorm (Ω : Type) [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] :
    ∃! h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧ ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x) := by
  obtain ⟨h,hh,norm⟩ := chainAbsoluteHeight Ω
  refine ⟨h, ⟨hh,norm⟩, ?_⟩
  intro h' hnorm
  funext x
  let L := IntermediateField.adjoin ℚ ({x} : Set Ω)
  letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=ℚ) x)
  letI : NumberField L := {}
  let a : L := ⟨x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  exact (hnorm.2 L L.val.toRingHom a).trans (norm L L.val.toRingHom a).symm

theorem rankStopHeightData {L Ω : Type} [Field L] [NumberField L]
    [Field Ω] [CharZero Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic] (W : WeierstrassCurve.Affine Ω)
    (ml : ((markedShort g₂ g₃).map (algebraMap L Ω)).toAffine = W) :
    ∃ (h : Ω → ℝ) (H : W.Point → ℝ) (h₀ : ℝ), (∀ x, 0 ≤ h x) ∧
      (∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
        h (f x) = affineHeight (fun _ : Unit => x)) ∧
      (∀ x y, H (x+y) + H (x-y) = 2 * H x + 2 * H y) ∧
      ∀ P, |h (markedX P) - 2 * H P| ≤ h₀ := by
  subst W
  obtain ⟨h,hh,norm⟩ := chainAbsoluteHeight Ω
  obtain ⟨H,h₀,law,diff⟩ := chainOmegaHeightAux (markedShort g₂ g₃) h norm
    (chainAddSubHeight (markedShort g₂ g₃))
  exact ⟨h,H,h₀,hh,norm,law,diff⟩

#print axioms rankStopHeightNorm
#print axioms rankStopHeightData
end Q484.HeightFull
