import JYHeightActual
import JYHeightClosed
import JLHeightGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart

namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {I J : Type} [DecidableEq I] [DecidableEq J] (K : Type) [Field K]
    {P S T : Scheme.{0}} (p : P ⟶ S) (s : pullback p p ⟶ T) (𝒰 : T.OpenCover)
    (a : 𝒰.I₀ → I) (b : 𝒰.I₀ → J)
    (e : ∀ i, pullback s (𝒰.f i) ≅ Spec (.of (MvPolynomial
      ({u : I // u ≠ a i} ⊕ {v : J // v ≠ b i}) K)))
    (d : ∀ i, 𝒰.X i ≅ (U K (a i,b i) : Scheme))
    (h : ∀ i, pullback.snd s (𝒰.f i) ≫ (d i).hom ≫ (standardChartIso K (a i,b i)).hom =
      (e i).hom ≫ chartSpec K (a i) (b i) ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K (a i,b i)).symm.toRingHom))

include h in
theorem jzSegreClosed : IsClosedImmersion s :=
  jyGlobalClosed K s 𝒰 a b (fun i => jyGenerated K (a i,b i)) e d h

include h in
theorem jzInversionGraph [IsSeparated p] {A : Scheme.{0}}
    (f : A ⟶ P) [IsClosedImmersion f] (inv : A ⟶ A)
    (overBase : inv ≫ f ≫ p = f ≫ p) (hinv : inv ≫ inv = 𝟙 A) :
    ∃ g : A ⟶ pullback p p, IsClosedImmersion (g ≫ s) ∧
      g ≫ pullback.fst p p = f ∧ g ≫ pullback.snd p p = inv ≫ f ∧
      inv ≫ g = g ≫ pullback.lift (pullback.snd p p) (pullback.fst p p)
        (pullback.condition (f := p) (g := p)).symm := by
  letI : IsClosedImmersion s := jzSegreClosed K p s 𝒰 a b e d h
  exact Q484.AddChange.closedSymmetricPair p f inv overBase hinv s

#print axioms jzInversionGraph
end Q484.Projection.ProjectiveChart

