import JZHeightClosed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (K : Type) [Field K]
    {P S : Scheme.{0}} (p : P ⟶ S)
    (s : pullback p p ⟶ space (I × J) K)
    (e : ∀ ij : I × J, pullback s (U K ij).ι ≅ Spec (.of (MvPolynomial
      ({u : I // u ≠ ij.1} ⊕ {v : J // v ≠ ij.2}) K)))
    (h : ∀ ij : I × J, pullback.snd s (U K ij).ι ≫ (standardChartIso K ij).hom =
      (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom))

include h in
theorem jzStandardSegreClosed : IsClosedImmersion s := by
  let 𝒰 := (space (I × J) K).openCoverOfIsOpenCover
    (fun ij : I × J => U K ij) (cover (I × J) K)
  refine jzSegreClosed K p s 𝒰 (fun ij => ij.1) (fun ij => ij.2) e
    (fun ij => Iso.refl _) ?_
  rintro ⟨i, j⟩
  simpa only [Iso.refl_hom, Category.id_comp] using! h (i, j)

include h in
theorem jzStandardGraphClosed [IsSeparated p] {A : Scheme.{0}}
    (f : A ⟶ P) [IsClosedImmersion f] (inv : A ⟶ A)
    (overBase : inv ≫ f ≫ p = f ≫ p) (hinv : inv ≫ inv = 𝟙 A) :
    ∃ g : A ⟶ pullback p p, IsClosedImmersion (g ≫ s) ∧
      g ≫ pullback.fst p p = f ∧ g ≫ pullback.snd p p = inv ≫ f ∧
      inv ≫ g = g ≫ pullback.lift (pullback.snd p p) (pullback.fst p p)
        (pullback.condition (f := p) (g := p)).symm := by
  letI : IsClosedImmersion s := jzStandardSegreClosed K p s e h
  exact Q484.AddChange.closedSymmetricPair p f inv overBase hinv s
end Q484.Projection.ProjectiveChart
