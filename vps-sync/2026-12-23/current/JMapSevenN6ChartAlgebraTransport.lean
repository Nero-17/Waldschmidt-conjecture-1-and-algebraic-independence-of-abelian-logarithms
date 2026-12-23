import Q484.Projection.ChartPullback
import Q484.Projection.Homogenize

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def n6ChartTransport {Y : Scheme.{0}} {V W : Y.Opens} (h : V = W) :
    Γ(Y,V) ≃+* Γ(Y,W) := by
  subst W
  exact RingEquiv.refl _

def n6ChartIndex (g : ℕ) : Fin g ≃ {j : Option (Fin g) // j ≠ none} where
  toFun j := ⟨some j, by simp⟩
  invFun j := j.val.get (by
    rcases j with ⟨_ | k,h⟩
    · exact (h rfl).elim
    · rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | j,h⟩
    · exact (h rfl).elim
    · rfl

theorem n6ChartAlgebraTransport {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) [IsIntegral Y.left]
    (π : Y.left ⟶ space (Option (Fin g)) K)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i) [Nonempty (e ⁻¹ᵁ U K i)]
    (inj : Function.Injective (π.app (U K none)).hom)
    (fin : (π.app (U K none)).hom.Finite)
    (s : Fin g → MvPolynomial I K)
    (linear : ∀ j, n6ChartTransport first
      (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
        e.app (U K i) (chartEquiv K i (specialize K i (s j))))
    (scalar : ∀ a : K, n6ChartTransport first
      (π.app (U K none) (sectionEquiv K none (ProjectiveChart.scalar K none a))) =
        e.app (U K i) (chartEquiv K i (C a))) :
    let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
      ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
    IsDomain Γ(Y.left,e ⁻¹ᵁ U K i) ∧ Function.Injective q ∧ q.Finite ∧
      ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (q.comp C)) ∧
      ∀ j, q (MvPolynomial.X j) = e.app (U K i) (chartEquiv K i (specialize K i (s j))) := by
  intro q
  let a := (renameEquiv K (n6ChartIndex g)).toRingEquiv
  have hf : a.toRingHom.Finite := RingHom.Finite.of_surjective _ a.surjective
  have hc : (chartEquiv K (none : Option (Fin g))).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (chartEquiv K _).surjective
  have ht : (n6ChartTransport first).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (n6ChartTransport first).surjective
  refine ⟨inferInstance, (n6ChartTransport first).injective.comp
    (inj.comp ((chartEquiv K _).injective.comp a.injective)), ht.comp (fin.comp (hc.comp hf)), ?_, ?_⟩
  · have hq : q.comp C = (e.app (U K i)).hom.comp ((chartEquiv K i).toRingHom.comp C) := by
      apply RingHom.ext
      intro r
      change n6ChartTransport first (π.app (U K none)
        (chartEquiv K none (rename (n6ChartIndex g) (C r)))) = _
      rw [rename_C, chartEquiv_C]
      exact scalar r
    rw [hq]
    exact chartPullback_projection Y e he i
  · intro j
    change n6ChartTransport first (π.app (U K none)
      (chartEquiv K none (rename (n6ChartIndex g) (MvPolynomial.X j)))) = _
    rw [rename_X, chartEquiv_X]
    exact linear j
end
end Q484.Projection
