import Q484.Projection.ChartPullbackOpen
import Q484.Projection.Veronese
import Q484.Projection.Atlas
import Q484.Projection.TorsorLocalized
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Extension.Generators

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry
open scoped TensorProduct
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F ι : Type} [Field F] (A : AbelianVariety F)
  (e : A.variety.left ⟶ space ι F) [IsClosedImmersion e]
  (he : e ≫ projection ι F = A.variety.hom) (i : ι)

include he in
theorem n6_delta_open (δ : Γ(A.variety.left, e ⁻¹ᵁ U F i)) (hne : δ ≠ 0) :
    (∃ (d : ℕ) (g : MvPolynomial ι F), g.IsHomogeneous d ∧
      e ⁻¹ᵁ Proj.basicOpen (grading ι F) (X i * g) = A.variety.left.basicOpen δ ∧
      ∃ f : A.variety.left ⟶ space (Veronese.Coord ι) F, IsClosedImmersion f ∧
        f ≫ projection (Veronese.Coord ι) F = A.variety.hom ∧
        f ⁻¹ᵁ U F none = A.variety.left.basicOpen δ) ∧
    IsAffineOpen (A.variety.left.basicOpen δ) ∧
    Nonempty (Γ((A.variety.left.basicOpen δ).toScheme, ⊤) ≃+* Localization.Away δ) ∧
    ∀ (Y : Scheme.{0}) (u : Y ⟶ A.variety.left) [Flat u],
      Dense (u ⁻¹ᵁ A.variety.left.basicOpen δ : Set Y) := by
  have hV := (affine_U F i).preimage e
  obtain ⟨ha,hd⟩ := dense_affine_basicOpen A hV δ hne
  refine ⟨?_,ha,⟨localizedSections hV δ⟩,?_⟩
  · obtain ⟨s, hs⟩ := e.app_surjective (U F i) (affine_U F i) δ
    obtain ⟨p, hp⟩ := (chartEquiv F i).surjective s
    obtain ⟨g, hg, hgp⟩ := exists_homogeneous_specialize i p le_rfl
    have hcut : e ⁻¹ᵁ Proj.basicOpen (grading ι F) (X i * g) =
        A.variety.left.basicOpen δ := by
      rw [basicOpen_specialize F i g hg, hgp, hp, Scheme.preimage_basicOpen, hs]
    exact ⟨p.totalDegree,g,hg,hcut,Veronese.reembed_open A e he i g hg hcut⟩
  · intro Y u hu y
    haveI := abelian_integral A
    obtain ⟨x,hx⟩ := hd.nonempty
    obtain ⟨z,hzy,hz⟩ := Flat.generalizingMap u (genericPoint_specializes (u y))
    refine closure_mono ?_ hzy.mem_closure
    apply Set.singleton_subset_iff.mpr
    change u z ∈ A.variety.left.basicOpen δ
    rw [hz]
    exact (genericPoint_specializes x).mem_open (A.variety.left.basicOpen δ).isOpen hx

theorem n6_delta_generators {B σ : Type} [CommRing B] [Algebra F B]
    (δ : B) (v : σ → Localization.Away δ)
    (hv : Function.Surjective (aeval (R := F) v))
    (L : Type) [Field L] [Algebra F L] :
    Function.Surjective (aeval (R := L)
      (fun j => (1 ⊗ₜ[F] v j : L ⊗[F] Localization.Away δ))) := by
  let G : Algebra.Generators F (Localization.Away δ) σ := .ofSurjective v hv
  exact (G.baseChange L).aeval_val_surjective

end Q484.Projection
