import Q484.HeightComplex.SchemeAffinePlane
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Local
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2800000

variable {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve.Affine K)
    (φ : A.pointsOver F →+ Point (W.baseChange F))
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)

    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (X Y : ℂ → ℂ)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (u : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (aff : ∀ z ∉ L.lattice, ∃ h, u z = Point.some (X z) (Y z/2) h)
    (zero : ∀ z ∈ L.lattice, u z = 0)
    (compat : ∀ (v : A.pointsOver F) z,
      l z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) v →
      complexPointEmbedding W F (φ v) = u z)
    (inj : Function.Injective φ)
    {I : Type} {J : I → Type} {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (baseMap : I → (G ⟶ A.variety)) (isMon : ∀ i, IsMonHom (baseMap i))
    (mark : ∀ i, J i → schemePoints A.variety (Over.mk (𝟙 (Spec (.of K)))))

noncomputable def schemeAffineDatum : MarkedProjectionData G A.variety F J where
  baseMap := baseMap
  isMon := isMon
  mark := mark
  curve := W
  affineOpen := e ⁻¹ᵁ U K 2
  affineX := hyperplaneEq e 2 0
  affineY := hyperplaneEq e 2 1
  nonsingular := by
    have h := schemeAffinePlane e W φ L l surj hz mem X Y coords u aff zero compat
    intro v hv
    cases he : φ v with
    | zero =>
      have hv₀ : v = 0 := inj (he.trans (map_zero φ).symm)
      subst v
      exact (h.1 hv).elim
    | some x y hn =>
      obtain ⟨_,hx,hy⟩ := h.2 v x y hn he
      rw [hx,hy]
      exact hn

theorem schemeAffineDatum_model :
    (schemeAffineDatum e W φ L l surj hz mem X Y coords u aff zero compat inj baseMap isMon mark).affine = ⇑φ := by
  have h := schemeAffinePlane e W φ L l surj hz mem X Y coords u aff zero compat
  exact (schemeAffineDatum e W φ L l surj hz mem X Y coords u aff zero compat inj baseMap isMon mark).affineModel φ h.1 h.2 inj

#print axioms schemeAffineDatum_model
end Q484.Height
