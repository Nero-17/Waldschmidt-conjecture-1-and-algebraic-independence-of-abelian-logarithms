import Q484.HeightFull.ActualBostKernel

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem actualBostKernelFactor {D S T R : Scheme.{0}} (f : D ⟶ S) (O : S.Opens)
    (B : D.Opens) (eq : B = f ⁻¹ᵁ O) (g : B.toScheme ⟶ O.toScheme)
    (hg : g ≫ O.ι = B.ι ≫ f) (r : Γ(O.toScheme,⊤))
    (o : R ⟶ O.toScheme) (zero : o.appTop r = 0)
    (a : T ⟶ D) (b : T ⟶ R) (ha : a ≫ f = b ≫ o ≫ O.ι) :
    ∃ t : T ⟶ B.toScheme, t ≫ B.ι = a ∧ t.appTop (g.appTop r) = 0 := by
  have hr : Set.range a ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι,eq]
    rintro _ ⟨x,rfl⟩
    change (a ≫ f) x ∈ O
    rw [ha]
    exact (o (b x)).property
  let t := IsOpenImmersion.lift B.ι a hr
  have ht : t ≫ B.ι = a := IsOpenImmersion.lift_fac _ _ _
  have he : t ≫ g = b ≫ o := by
    apply (cancel_mono O.ι).mp
    rw [Category.assoc,hg,← Category.assoc,ht,ha,Category.assoc]
  refine ⟨t,ht,?_⟩
  rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,he,Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply,zero,map_zero]

#print axioms actualBostKernelFactor
end Q484.HeightFull
