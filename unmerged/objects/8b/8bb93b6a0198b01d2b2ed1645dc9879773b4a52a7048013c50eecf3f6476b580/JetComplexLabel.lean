import Q484.CrystalFull.JetModelSlopePeriod

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
open scoped PeriodPair

variable {F Y : Type} [Field F] [DecidableEq F] [DecidableEq ℂ] [AddCommGroup Y]
    {N : ℕ} (E : WeierstrassCurve F)
    (e : killedBy N E.toAffine.Point ≃+ killedBy N Y)
    (j : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point)

set_option maxHeartbeats 600000 in
theorem jetComplexLabel (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π) :
    ∃ z : killedBy N Y → ℂ,
      (∀ T, N • z T ∈ L.lattice) ∧
      (∀ T U, z T - z U ∈ L.lattice ↔ T = U) ∧
      (∀ T U, z T + z U - z (T+U) ∈ L.lattice) ∧
      (∀ T, z T ∈ L.lattice ↔ T = 0) ∧
      ∀ T, T ≠ 0 →
        ℘[L] (z T) = j (affineCoords E.toAffine (e.symm T).val false + E.b₂/12) ∧
        ℘'[L] (z T) = j (2*affineCoords E.toAffine (e.symm T).val true +
          E.a₁*affineCoords E.toAffine (e.symm T).val false + E.a₃) := by
  letI : Algebra F ℂ := j.toAlgebra
  let r : E.toAffine.Point →+ (E.map j).toAffine.Point := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F ℂ)
  have inj : Function.Injective r :=
    WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F ℂ)
  choose z hz using fun T => surj (r (e.symm T).val)
  have zero (T) : z T ∈ L.lattice ↔ T = 0 := by
    rw [← ker,hz,← map_zero r,inj.eq_iff]
    exact (show (e.symm T).val = 0 ↔ e.symm T = 0 from
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩).trans e.symm.map_eq_zero_iff
  refine ⟨z,?_,?_,?_,zero,?_⟩
  · intro T
    rw [← ker,map_nsmul,hz,← map_nsmul,(e.symm T).property,map_zero]
  · intro T U
    rw [← ker,map_sub,hz,hz,sub_eq_zero,inj.eq_iff]
    exact (show (e.symm T).val = (e.symm U).val ↔ e.symm T = e.symm U from
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩).trans e.symm.injective.eq_iff
  · intro T U
    rw [← ker,map_sub,map_add,hz,hz,hz,sub_eq_zero,← map_add,map_add e.symm]
    rfl
  · intro T nt
    have xy (P : E.toAffine.Point) (a : Bool) :
        affineCoords (E.map j).toAffine (r P) a = j (affineCoords E.toAffine P a) := by
      cases P with
      | zero => change 0 = j 0; rw [map_zero]
      | some x y h => cases a <;> rfl
    obtain ⟨hx,hy⟩ := coord (z T) (mt (zero T).mp nt)
    rw [hz,xy,WeierstrassCurve.map_b₂] at hx
    rw [hz,xy,xy] at hy
    simp only [map_add,map_mul,map_div₀,map_ofNat]
    exact ⟨hx,hy⟩

end Q484.CrystalFull

