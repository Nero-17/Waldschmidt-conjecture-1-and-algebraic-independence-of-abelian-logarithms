import Q484.HeightFull.ChosenGeneratorRoot
namespace Q484.Height
variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    (F : IntermediateField K L) {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : (((IsScalarTower.toAlgHom K L ℂ).comp F.val).restrictScalars ℚ)
      ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
include hroot
theorem rankStopSectionLayerRoot (a : ZMod N) :
    algebraMap F L ((root a).val.toMul : F) =
      (((canonicalBettiRoot L N (NeZero.ne N)).symm a).val.toMul : L) := by
  apply (algebraMap L ℂ).injective
  exact chosenGeneratorRoot (((IsScalarTower.toAlgHom K L ℂ).comp F.val).restrictScalars ℚ).toRingHom
    root hroot L a

theorem rankStopSectionLayerRootUnits (a : ZMod N) :
    Units.map (algebraMap F L).toMonoidHom (root a).val.toMul =
      ((canonicalBettiRoot L N (NeZero.ne N)).symm a).val.toMul :=
  Units.ext (rankStopSectionLayerRoot F root hroot a)

theorem rankStopSectionLayerRootAdd (a : ZMod N) :
    Additive.ofMul (Units.map (algebraMap F L).toMonoidHom (root a).val.toMul) =
      ((canonicalBettiRoot L N (NeZero.ne N)).symm a).val :=
  congrArg Additive.ofMul (rankStopSectionLayerRootUnits F root hroot a)
#print axioms rankStopSectionLayerRoot
#print axioms rankStopSectionLayerRootUnits
#print axioms rankStopSectionLayerRootAdd
end Q484.Height
