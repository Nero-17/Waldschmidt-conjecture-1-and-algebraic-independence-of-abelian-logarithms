import JActual39Arrow
import JActual39GraphPresentation
namespace Q484.Main
open MvPolynomial CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped Classical
variable {σ τ υ R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra ℚ R] [Algebra ℚ S] [Algebra ℚ T]

theorem v10_graph_composition (φ : MvPolynomial σ ℚ →ₐ[ℚ] R)
    (ψ : MvPolynomial τ ℚ →ₐ[ℚ] S) (χ : MvPolynomial υ ℚ →ₐ[ℚ] T)
    (f : R →ₐ[ℚ] S) (g : S →ₐ[ℚ] T)
    (hs : Function.Surjective ψ) (ht : Function.Surjective χ) :
    ∃ (a : σ → Actual39Polynomial τ) (b : τ → Actual39Polynomial υ)
      (c : σ → Actual39Polynomial υ),
      let u : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial τ ℚ := aeval (fun i => actual39_unpack (a i))
      let v : MvPolynomial τ ℚ →ₐ[ℚ] MvPolynomial υ ℚ := aeval (fun i => actual39_unpack (b i))
      let w : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial υ ℚ := aeval (fun i => actual39_unpack (c i))
      (∀ P, φ P = 0 → ψ (u P) = 0) ∧
      (∀ P, ψ P = 0 → χ (v P) = 0) ∧
      (∀ P, χ (v (u P) - w P) = 0) ∧
      (∀ P, χ (w P) = g (f (φ P))) := by
  obtain ⟨a,ha,ka⟩ := actual39_arrow φ ψ f hs
  obtain ⟨b,hb,kb⟩ := actual39_arrow ψ χ g ht
  obtain ⟨c,hc,_⟩ := actual39_arrow φ χ (g.comp f) ht
  refine ⟨a,b,c,?_⟩
  intro u v w
  have ea (P) : ψ (u P) = f (φ P) := DFunLike.congr_fun ha P
  have eb (P) : χ (v P) = g (ψ P) := DFunLike.congr_fun hb P
  have ec (P) : χ (w P) = g (f (φ P)) := DFunLike.congr_fun hc P
  refine ⟨ka,kb,?_,ec⟩
  intro P
  rw [map_sub,eb,ea,ec,sub_self]

theorem v10_overlap_maps {X : Scheme.{0}} (U : Scheme.OpenCover.{0,0} X)
    (i j : U.I₀) :
    (U.f i).appTop ≫ (pullback.fst (U.f i) (U.f j)).appTop =
      (U.f j).appTop ≫ (pullback.snd (U.f i) (U.f j)).appTop := by
  have h : pullback.fst (U.f i) (U.f j) ≫ U.f i =
      pullback.snd (U.f i) (U.f j) ≫ U.f j := pullback.condition
  simpa only [Scheme.Hom.comp_appTop] using congrArg (fun f => f.appTop) h
end Q484.Main
