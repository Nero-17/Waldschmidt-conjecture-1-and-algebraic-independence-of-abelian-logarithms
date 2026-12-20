import Q484.CrystalFull.JetModelCenterOfPeriods
namespace Q484.CrystalFull
open Q484.Height WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable {F K L : Type} [Field F] [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra F L] [IsAlgClosed L] [Algebra L ℂ]
theorem jetModelPullCount (φ : F →+* K) (E : WeierstrassCurve F) [E.IsElliptic]
    (exp : ℂ →+ ((E.toAffine.baseChange L).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ)
    (onto : Function.Surjective exp) (inj : Function.Injective Λ)
    (ker : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (d : ℕ) (hd : d ≠ 0) :
    Nat.card {T : (E.map φ).toAffine.Point // d • T = 0} = d^2 := by
  letI := φ.toAlgebra
  let M := AlgebraicClosure F
  let g : M →ₐ[F] L := IsAlgClosed.lift
  letI : Algebra M ℂ := ((algebraMap L ℂ).comp g.toRingHom).toAlgebra
  have eq : (E.toAffine.baseChange M).baseChange ℂ = (E.toAffine.baseChange L).baseChange ℂ := by
    have h (x : F) : algebraMap M ℂ (algebraMap F M x) = algebraMap L ℂ (algebraMap F L x) :=
      congrArg (algebraMap L ℂ) (g.commutes x)
    ext <;> exact h _
  have per : ∃ e : ℂ →+ ((E.toAffine.baseChange M).baseChange ℂ).Point,
      Function.Surjective e ∧ ∀ v, e v = 0 ↔ ∃ z, Λ z = v := by
    rw [eq]
    exact ⟨exp,onto,ker⟩
  obtain ⟨e,he,hker⟩ := per
  have co := torsionCountOfPeriods (L:=M) E.toAffine e Λ he inj hker d hd
  let j : M →ₐ[F] K := IsAlgClosed.lift
  let t := Point.map (W' := E.toAffine) j
  have it := Point.map_injective (W' := E.toAffine) j
  obtain ⟨fin,le⟩ := jetModelDivisionBound (E.map φ) d (Nat.cast_ne_zero.mpr hd)
    (fun n _ => jetModelJin _ n)
  letI : Finite {T : (E.map φ).toAffine.Point // d • T = 0} := fin
  refine le_antisymm le ?_
  rw [← co]
  exact Nat.card_le_card_of_injective
    (fun P => ⟨t P.val,(map_nsmul t P.val d).symm.trans ((congrArg t P.property).trans (map_zero t))⟩)
    (fun _ _ h => Subtype.ext (it (congrArg Subtype.val h)))
#print axioms jetModelPullCount
end Q484.CrystalFull
