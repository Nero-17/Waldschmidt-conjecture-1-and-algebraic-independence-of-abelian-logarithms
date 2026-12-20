import Q484.HeightFull.RankMilneRealUniformization
import Q484.HeightFull.RankMilneUniform

namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Filter
open scoped Classical
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

theorem rankMilneGraph {H I U L K : Type} [AddCommGroup H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K] [IsGalois L K]
    [IsAlgClosed K] [CharZero K] (τ : K →ₐ[L] ℂ)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (marks : I → (markedShort g₂ g₃).Point)
    (hg₂ : ∃ a : ℚ, g₂ = algebraMap ℚ L a)
    (hg₃ : ∃ a : ℚ, g₃ = algebraMap ℚ L a)
    (hp : ∀ i, ∃ a b : ℚ, markedX (marks i) = algebraMap ℚ L a ∧
      markedY (marks i) = algebraMap ℚ L b)
    (identify : H ≃+ ((markedShort g₂ g₃).baseChange K).Point)
    (realizes : AddMonoid.End H → U → Prop)
    (graph : ∀ f u, realizes f u → f = 0 ∨ ∃ P Q : Bool → MvPolynomial Bool K,
      ∀ᶠ x in cofinite, onGraph ((markedShort g₂ g₃).baseChange K) P Q x
        (identify (f (identify.symm x))))
    (uniform : RankMilneRealUniformization) :
    let points := fun i => weierstrassBasePoint (markedShort g₂ g₃) K (marks i)
    (∀ f u, realizes f u → ∃ n : ℤ, ∀ y, f y = n • y) ∨
    ∃ (θ c : AddMonoid.End ((markedShort g₂ g₃).baseChange K).Point) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ i, c (points i) = points i) ∧
      (∀ y, c (θ y) = t • c y - θ (c y)) ∧
      ∀ f u, realizes f u → ∃ a b : ℤ, ∀ y,
        identify (f y) = a • identify y + b • θ (identify y) := by
  intro points
  obtain ⟨σ,hσ⟩ := rankMilneConjField τ
  obtain ⟨c,cinj,cx,cy,fix⟩ := rankMilneConjFix σ g₂ g₃ marks hg₂ hg₃ hp
  have rat (x : L) (hx : ∃ a : ℚ, x = algebraMap ℚ L a) :
      σ.toRingHom (algebraMap L K x) = algebraMap L K x := by
    obtain ⟨a,rfl⟩ := hx
    rw [← Rat.cast_id a, map_ratCast, map_ratCast, map_ratCast]
  let W := ((markedShort g₂ g₃).baseChange K).toAffine
  letI : W.IsElliptic := by
    change ((markedShort g₂ g₃).map (algebraMap L K)).IsElliptic
    infer_instance
  have hw : (W.map σ.toRingHom).toAffine = W := by
    change ((((markedShort g₂ g₃).map (algebraMap L K)).toAffine).map σ.toRingHom).toAffine =
      ((markedShort g₂ g₃).map (algebraMap L K)).toAffine
    rw [markedShort_map,markedShort_map,rat _ hg₂,rat _ hg₃]
  obtain ⟨p,Λ,sur,ker,span,hc,hl⟩ := uniform K τ.toRingHom σ hσ W hw c cinj cx cy
  refine rankMilneUniform identify points realizes p (abscissaPoint W τ.toRingHom)
    sur (abscissaPoint_injective W τ.toRingHom) Λ ker span c fix hc ?_
  intro f u hf
  rcases graph f u hf with rfl | ⟨P,Q,h⟩
  · exact ⟨0,fun z x _ => by simp; exact (map_zero p).trans (map_zero (abscissaPoint W τ.toRingHom)).symm⟩
  · exact hl (identify.toAddMonoidHom.comp (f.comp identify.symm.toAddMonoidHom)) P Q h

end Q484.HeightFull
#print axioms Q484.HeightFull.rankMilneGraph
