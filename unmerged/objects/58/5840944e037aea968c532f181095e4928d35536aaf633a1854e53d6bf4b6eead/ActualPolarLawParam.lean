import Q484.HeightFull.ActualPolarLawShared
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {V : S.Opens}
noncomputable def polarCoordinate (s : Γ(V.toScheme,⊤))
    (p : Spec (.of ℂ) ⟶ S) : ℂ := by
  classical
  exact if h : ∃ x : Spec (.of ℂ) ⟶ V.toScheme, x ≫ V.ι = p then
    (Scheme.ΓSpecIso (.of ℂ)).hom (h.choose.appTop s) else 0

theorem polarCoordinate_read (s : Γ(V.toScheme,⊤)) (x : Spec (.of ℂ) ⟶ V.toScheme) :
    (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop s) = polarCoordinate (V := V) s (x ≫ V.ι) := by
  have h : ∃ y : Spec (.of ℂ) ⟶ V.toScheme, y ≫ V.ι = x ≫ V.ι := ⟨x,rfl⟩
  unfold polarCoordinate
  rw [dif_pos h,(cancel_mono V.ι).mp h.choose_spec]

#print axioms polarCoordinate_read
end Q484.HeightFull.ActualVectorAtlas
