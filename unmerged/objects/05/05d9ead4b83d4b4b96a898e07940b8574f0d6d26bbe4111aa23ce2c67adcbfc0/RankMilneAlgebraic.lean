import Q484.HeightFull.RankMilneProduct
import Q484.HeightFull.RankMilneExtension
import Q484.HeightFull.RankMilneClear

namespace Q484.HeightFull
open Q484.Crystal Q484.Height Filter WeierstrassCurve.Affine
open scoped Classical

/-- Regular maps of the projective elliptic curve are closed under translations.
For a separated target the equalizer is closed, hence finite or the full curve. -/
def RankMilneRegularCurve (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (Regular : (W.toAffine.Point → W.toAffine.Point) → Prop) : Prop :=
  RankMilneExtension W Regular ∧
  (∀ u, Regular u → ∀ a b, Regular (fun x => u (a+x)+b)) ∧
  ∀ u v, Regular u → Regular v → Set.Finite {x | u x = v x} ∨ u = v

theorem rankMilneAlgebraic {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (τ : K →+* ℂ)
    (Regular : ((E.map τ).toAffine.Point → (E.map τ).toAffine.Point) → Prop)
    (source : RankMilneRegularCurve (E.map τ) Regular)
    (f : AddMonoid.End E.Point) (P Q : Bool → MvPolynomial Bool K)
    (h : ∀ᶠ x in cofinite, onGraph E P Q x (f x)) :
    ∃ G : AddMonoid.End (E.map τ).toAffine.Point, Regular G ∧
      ∀ x, G (abscissaPoint E τ x) = abscissaPoint E τ (f x) := by
  letI : Infinite E.Point := infinite_affine_points E
  obtain ⟨g,hg,agree⟩ := rankMilneExtensionCofinite (E.map τ) Regular source.1
    (MvPolynomial.map τ ∘ P) (MvPolynomial.map τ ∘ Q)
    (rankMilneClearDvd E τ f P Q h) (rankMilneClearNz E τ f P Q h)
    (abscissaPoint E τ) f (rankMilneClear E τ f P Q h)
  obtain ⟨G,hG,hf⟩ := rankMilneProduct (abscissaPoint E τ) (abscissaPoint_injective E τ)
    f g Regular source.2.1 source.2.2 hg agree
  exact ⟨G, (funext hG : (G : _ → _) = g).symm ▸ hg, hf⟩
#print axioms rankMilneAlgebraic
end Q484.HeightFull
