import JZHeightStandard

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

noncomputable def jaaCoordinates {R T : CommRingCat.{0}}
    (f : Spec R ⟶ Spec T) : T →+* R :=
  (AlgebraicGeometry.Scheme.Spec.preimage f).unop.hom

theorem jaaSpec_ext {σ : Type} {K : Type} [Field K] {R : CommRingCat.{0}}
    (f g : Spec R ⟶ Spec (.of (MvPolynomial σ K)))
    (hc : ∀ c : K, jaaCoordinates f (C c) = jaaCoordinates g (C c))
    (hx : ∀ x : σ, jaaCoordinates f (X x) = jaaCoordinates g (X x)) :
    f = g := by
  have he : jaaCoordinates f = jaaCoordinates g := by
    apply RingHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact hc c
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul_X u x hu => rw [map_mul, map_mul, hu, hx]
  have hp : AlgebraicGeometry.Scheme.Spec.preimage f = AlgebraicGeometry.Scheme.Spec.preimage g := by
    apply Quiver.Hom.unop_inj
    ext p
    exact DFunLike.congr_fun he p
  simpa using congrArg (fun t => AlgebraicGeometry.Scheme.Spec.map t) hp

variable {I J : Type} [DecidableEq I] [DecidableEq J] (K : Type) [Field K]
    {P S : Scheme.{0}} (p : P ⟶ S)
    (s : pullback p p ⟶ space (I × J) K)
    (e : ∀ ij : I × J, pullback s (U K ij).ι ≅ Spec (.of (MvPolynomial
      ({u : I // u ≠ ij.1} ⊕ {v : J // v ≠ ij.2}) K)))

noncomputable def jaaRestricted (ij : I × J) :=
  (e ij).inv ≫ pullback.snd s (U K ij).ι ≫ (standardChartIso K ij).hom ≫
    Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).toRingHom)

theorem jaaSquareClosed
    (hc : ∀ (ij : I × J) (c : K),
      jaaCoordinates (jaaRestricted K p s e ij) (C c) =
      jaaCoordinates (chartSpec K ij.1 ij.2) (C c))
    (hx : ∀ (ij : I × J) (x : {t : I × J // t ≠ ij}),
      jaaCoordinates (jaaRestricted K p s e ij) (X x) =
      jaaCoordinates (chartSpec K ij.1 ij.2) (X x)) :
    IsClosedImmersion s := by
  apply jzStandardSegreClosed K p s e
  intro ij
  have he := jaaSpec_ext (jaaRestricted K p s e ij)
    (chartSpec K ij.1 ij.2) (hc ij) (hx ij)
  let u := CommRingCat.ofHom (jyChartEquiv K ij).toRingHom
  let v := CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom
  have hv : v ≫ u = 𝟙 _ := by
    ext z
    exact (jyChartEquiv K ij).apply_symm_apply z
  have hi : Spec.map u ≫ Spec.map v = 𝟙 _ := by
    rw [← Spec.map_comp, hv, Spec.map_id]
  rw [← he]
  unfold jaaRestricted
  change _ = (e ij).hom ≫ ((e ij).inv ≫ pullback.snd s (U K ij).ι ≫
    (standardChartIso K ij).hom ≫ Spec.map u) ≫ Spec.map v
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hi, Category.comp_id]

end Q484.Projection.ProjectiveChart
