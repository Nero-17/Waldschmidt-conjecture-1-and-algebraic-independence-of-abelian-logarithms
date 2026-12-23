import Q484.AddGraph.Standard
import Q484.Projection.VeroneseCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem n7TestPull {X S Y : Scheme.{0}} (e : X ⟶ Y) (U : Y.Opens)
    (hV : IsAffineOpen (e ⁻¹ᵁ U)) (v : S ⟶ Spec Γ(X, e ⁻¹ᵁ U)) :
    ∃ h : (v ≫ hV.fromSpec ≫ e) ⁻¹ᵁ U = ⊤, ∀ z : Γ(Y,U),
      v.appTop ((Scheme.ΓSpecIso Γ(X, e ⁻¹ᵁ U)).inv (e.app U z)) =
        (v ≫ hV.fromSpec ≫ e).appLE U ⊤ h.ge z := by
  have self : hV.fromSpec.appLE (e ⁻¹ᵁ U) ⊤ hV.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X, e ⁻¹ᵁ U)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    have cancel : (eqToHom hV.fromSpec_preimage_self).op ≫
        (homOfLE hV.fromSpec_preimage_self.ge).op = 𝟙 _ := Subsingleton.elim _ _
    rw [cancel, CategoryTheory.Functor.map_id, Category.comp_id]
  have hg : (hV.fromSpec ≫ e) ⁻¹ᵁ U = ⊤ := hV.fromSpec_preimage_self
  have h : (v ≫ hV.fromSpec ≫ e) ⁻¹ᵁ U = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hg, Scheme.Hom.preimage_top]
  have chart : (hV.fromSpec ≫ e).appLE U ⊤ hg.ge =
      e.app U ≫ (Scheme.ΓSpecIso Γ(X, e ⁻¹ᵁ U)).inv := by
    rw [Scheme.Hom.comp_appLE]
    exact congrArg (fun f => e.app U ≫ f) self
  refine ⟨h, fun z => ?_⟩
  have eqn : (e.app U ≫ (Scheme.ΓSpecIso Γ(X, e ⁻¹ᵁ U)).inv) ≫ v.appTop =
      (v ≫ hV.fromSpec ≫ e).appLE U ⊤ h.ge := by
    have he := Scheme.Hom.appLE_comp_appLE v (hV.fromSpec ≫ e) U ⊤ ⊤ hg.ge le_rfl
    have hv : v.appLE ⊤ ⊤ le_rfl = v.appTop := Scheme.Hom.appLE_eq_app v (U := ⊤)
    rw [hv, chart] at he
    exact he
  exact ConcreteCategory.congr_hom eqn z

/-- The three legs are evaluated on schemes, without reducing the test
scheme or passing to geometric points. The open witness precedes k. -/
theorem n7GraphTestCoord {K I : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)
    (D : Standard A e a) {S : Scheme.{0}} (u : S ⟶ D.T.left) (s : Fin 3) :
    let w := u ≫ (D.p s).left ≫ (chartMap A e a s).left ≫ e
    ∃ h : w ⁻¹ᵁ U K (a s) = ⊤, ∀ k,
      u.appTop (D.coord (ratios A e a) (s,k)) =
        Q484.Projection.Veronese.coord w (a s) h k := by
  have pull := n7TestPull e (U K (a s)) ((affine_U K (a s)).preimage e)
    (u ≫ (D.p s).left)
  rw [Category.assoc] at pull
  obtain ⟨h, eqn⟩ := pull
  exact ⟨h, fun k => eqn (sectionEquiv K (a s) (ratio K (a s) k))⟩

#print axioms n7GraphTestCoord
end Q484.PackSeven
