import Q484.AddGraph.Standard
import Q484.AddGraph.Normalized

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGraph
noncomputable section
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type} [Field K]

private theorem n7SpecExt {R : Type} [CommRing R] [Algebra K R]
    (v : I → R) (gen : Function.Surjective (MvPolynomial.aeval (R := K) v))
    {S : Scheme} (f g : S ⟶ Spec (.of R))
    (base : f ≫ chartBase K R = g ≫ chartBase K R)
    (hv : ∀ k, f.appTop ((Scheme.ΓSpecIso (.of R)).inv (v k)) =
      g.appTop ((Scheme.ΓSpecIso (.of R)).inv (v k))) : f = g := by
  apply ext_of_isAffine
  have hc : CommRingCat.ofHom (algebraMap K R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop =
      CommRingCat.ofHom (algebraMap K R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop := by
    unfold chartBase at base
    rw [← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Category.assoc, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, base]
  have all (x : R) : f.appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      g.appTop ((Scheme.ΓSpecIso (.of R)).inv x) := by
    obtain ⟨p, rfl⟩ := gen x
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact ConcreteCategory.congr_hom hc a
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, MvPolynomial.aeval_X, hp, hv]
  rw [← cancel_epi (Scheme.ΓSpecIso (.of R)).inv]
  ext x
  exact all x

variable (A : AbelianVariety K) (e : A.variety.left ⟶ space I K)
  [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
  (a : Fin 3 → I) (D : Standard A e a)

include he in
/-- The scheme-theoretic zero fibre, tested on every scheme over K.
The right side is precisely the factorization condition through the quotient. -/
theorem n7GraphZeroFibreIdeal
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K (a 1)) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let φ := ambientEval _ z hz
    let y₀ := fun k => φ (ratios A e a 1 k)
    y₀ (a 1) = 1 ∧ ∀ (S : Over (Spec (.of K))) (f : S ⟶ D.T),
      (f.left ≫ (D.p 1).left ≫ (chartMap A e a 1).left = S.hom ≫ z.left ↔
        Ideal.span (Set.range (fun k => D.coord (ratios A e a) (1,k) -
          algebraMap K Γ(D.T.left, ⊤) (y₀ k))) ≤ RingHom.ker f.left.appTop.hom) := by
  intro z φ y₀
  constructor
  · simp only [y₀, ratios, ratio_diag]
    exact (congrArg φ ((congrArg (fun x => (e.app (U K (a 1))) x)
      (map_one (sectionEquiv K (a 1)))).trans (map_one (e.app (U K (a 1))).hom))).trans (map_one φ)
  intro S f
  let g := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have gz : g ≫ (chartMap A e a 1).left = z.left :=
    ambientEval_fromSpec _ z hz ((affine_U K (a 1)).preimage e)
  have gb : g ≫ chartBase K (rings A e a 1) = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (rings A e a 1))) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext x
    exact φ.commutes x
  have mono : Mono (chartMap A e a 1).left := by
    change Mono ((affine_U K (a 1)).preimage e).fromSpec
    infer_instance
  have hf : f.left ≫ D.T.hom = S.hom := Over.w f
  have hp : (D.p 1).left ≫ chartBase K (rings A e a 1) = D.T.hom := Over.w (D.p 1)
  have scalar (k : I) : (S.hom ≫ g).appTop
      ((Scheme.ΓSpecIso (.of (rings A e a 1))).inv (ratios A e a 1 k)) =
      f.left.appTop (algebraMap K Γ(D.T.left, ⊤) (y₀ k)) := by
    unfold g
    rw [pullGlobal S S.hom φ (ratios A e a 1 k)]
    change S.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv (y₀ k)) =
      f.left.appTop (D.T.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv (y₀ k)))
    rw [show D.T.hom.appLE ⊤ ⊤ (by simp) = D.T.hom.appTop from
      Scheme.Hom.appLE_eq_app D.T.hom (U := ⊤), ← hf, Scheme.Hom.comp_appTop]
    rfl
  rw [← gz, ← Category.assoc, ← Category.assoc, cancel_mono, Ideal.span_le]
  constructor
  · intro h
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
    change (f.left ≫ (D.p 1).left).appTop
      ((Scheme.ΓSpecIso (.of (rings A e a 1))).inv (ratios A e a 1 k)) = _
    rw [h]
    exact scalar k
  · intro h
    apply n7SpecExt (ratios A e a 1) (chartGen A.variety e he (a 1))
    · rw [Category.assoc, hp, hf, Category.assoc, gb, Category.comp_id]
    · intro k
      have hk := h (Set.mem_range_self k)
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero] at hk
      rw [scalar]
      exact hk
end
end Q484.AddGraph
