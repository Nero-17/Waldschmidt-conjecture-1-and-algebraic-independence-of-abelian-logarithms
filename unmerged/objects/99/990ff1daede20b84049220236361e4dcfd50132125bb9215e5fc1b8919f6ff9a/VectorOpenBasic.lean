import Q484.HeightFull.VectorOpenSquare
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenBasic {X : Scheme.{0}} (U V O : X.Opens) (hV : V ≤ O)
    (s w h : Γ(O.toScheme,⊤)) (eV : V = O.ι ''ᵁ (O.toScheme.basicOpen h))
    (eU : O.ι ⁻¹ᵁ U = O.toScheme.basicOpen w) (eqw : w*h=s^3) :
    V.toScheme.basicOpen ((X.homOfLE hV).appTop s) = V.ι ⁻¹ᵁ U := by
  have e : O.toScheme.basicOpen s = O.toScheme.basicOpen w ⊓ O.toScheme.basicOpen h := by
    rw [← Scheme.basicOpen_mul,eqw,pow_succ,pow_two,Scheme.basicOpen_mul,
      Scheme.basicOpen_mul,inf_idem,inf_idem]
  have eh : (X.homOfLE hV) ⁻¹ᵁ (O.toScheme.basicOpen h) = ⊤ := by
    rw [← O.ι.preimage_image_eq (O.toScheme.basicOpen h),← eV,
      ← Scheme.Hom.comp_preimage,Scheme.homOfLE_ι]
    ext x
    exact iff_of_true x.property trivial
  rw [← Scheme.preimage_basicOpen_top,e,← eU,← Scheme.homOfLE_ι X hV,
    Scheme.Hom.comp_preimage]
  ext x
  exact and_iff_left (show x ∈ (X.homOfLE hV) ⁻¹ᵁ (O.toScheme.basicOpen h) by rw [eh]; trivial)

#print axioms vectorOpenBasic
end Q484.HeightFull
