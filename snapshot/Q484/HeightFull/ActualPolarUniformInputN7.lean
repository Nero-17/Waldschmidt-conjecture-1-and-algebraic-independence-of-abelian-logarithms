import Q484.HeightFull.ActualPolarRepOriginN7

open Q484.Geometry Q484.Height Q484.Curve Q484.Main
open Q484.Height.MarkedProjection Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section

theorem actualPolarUniformInputN7
    {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (exp : ℂ →+ (markedShort g₂ g₃).Point)
    {S P Y : ℂ → ℂ} {Λ : Set ℂ}
    (surj : Function.Surjective exp)
    (zeros : ∀ z, S z = 0 ↔ z ∈ Λ)
    (kerExp : ∀ z, exp z = 0 ↔ z ∈ Λ)
    (affExp : ∀ z ∉ Λ, ∃ h, exp z = .some (P z) (Y z / 2) h) :
    ∃ uniform : ℂ →+ curve.pointsOver ℂ, Function.Surjective uniform ∧
      (∀ z, S z = 0 ↔ uniform z = 0) ∧
      (∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z / 2) h) := by
  refine ⟨u.symm.toAddMonoidHom.comp exp, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := surj (u y)
    exact ⟨z, show u.symm (exp z) = y by rw [hz, u.symm_apply_apply]⟩
  · intro z
    change S z = 0 ↔ u.symm (exp z) = 0
    rw [zeros z, ← kerExp z, ← map_zero u.symm, u.symm.injective.eq_iff]
  · intro z hz
    obtain ⟨h, he⟩ := affExp z (fun hmem => hz ((zeros z).mpr hmem))
    refine ⟨h, ?_⟩
    change u (u.symm (exp z)) = _
    rw [u.apply_symm_apply, he]

#print axioms actualPolarUniformInputN7
end
end Q484.HeightFull.ActualVectorAtlas
