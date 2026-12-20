import Q484.HeightFull.SigmaPoint
namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (d : SlopeDisc S A X Y ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, S t ≠ 0 → ∃ he, u t = Point.some (X t) (Y t/2) he)

include h₁ h₂ h₃ aff h d in
theorem affine_gal_lift (g : L ≃ₐ[K] L)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0) :
    letI := weierstrassAction W L
    ∀ (b : Point (W.baseChange L)) (z t : ℂ), u z = complexPointEmbedding W L b →
      u t = complexPointEmbedding W L (g • b) → b ≠ 0 →
      GalMatch g (X z) (X t) ∧ GalMatch g (Y z) (Y t) ∧
      GalMatch g (deriv Y z) (deriv Y t) := by
  letI := weierstrassAction W L
  intro b z t ez et hb
  have hbg : g • b ≠ 0 := by
    intro e
    apply hb
    simpa using congrArg (fun z => g⁻¹ • z) e
  have hs : S z ≠ 0 := by
    rw [Ne,zeroes,ez,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact hb
  have hg : S t ≠ 0 := by
    rw [Ne,zeroes,et,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact hbg
  cases b with
  | zero => exact False.elim (hb rfl)
  | some x y he =>
    obtain ⟨hx,hy⟩ := affine_xy W u aff x y he _ hs ez
    have eq := et
    change u _ = complexPointEmbedding W L (Point.map (W' := W) g.toAlgHom (Point.some x y he)) at eq
    rw [Point.map_some] at eq
    obtain ⟨hx',hy'⟩ := affine_xy W u aff _ _ _ _ hg eq
    refine ⟨⟨x,hx,hx'⟩,⟨2*y,hy,by rw [map_mul,map_ofNat]; exact hy'⟩,
      6*x^2+2*algebraMap K L W.a₄,?_,?_⟩
    · rw [affine_dy W h₁ h₂ h₃ h d u aff _ hs,map_add,map_mul,map_ofNat,map_pow,hx,map_mul,map_ofNat]
    · rw [affine_dy W h₁ h₂ h₃ h d u aff _ hg]
      change algebraMap L ℂ (g x) = _ at hx'
      simp only [map_add,map_mul,map_ofNat,map_pow,AlgEquiv.commutes,hx']

end
end Q484.Height.SigmaPeriods


