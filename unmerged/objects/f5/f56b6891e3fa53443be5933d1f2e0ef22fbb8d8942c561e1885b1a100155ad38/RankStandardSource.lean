import Q484.HeightFull.RankStandardDifferential
import Q484.HeightFull.RankStandardPrimitive
import Q484.HeightFull.RankStandardTopology
import Q484.HeightFull.RankStandardTopologyGroup
import Q484.HeightFull.RankStandardTopologyCompact

namespace Q484.Height
open Filter Topology
open scoped Classical
local instance rankLocalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Local formal logarithm with normalized invariant differential, in
the original integral Weierstrass equation. -/
def rankLongSource : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes), W.Δ ≠ 0 →
    letI := rankProjectiveTopology W p
    let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
    ∀ w : ℚ_[p.val] → ℚ_[p.val], AnalyticAt ℚ_[p.val] w 0 → w 0 = 0 →
      (∀ᶠ z in 𝓝 0, w z = z^3 + (W.a₁ : ℚ_[p.val])*z*w z + (W.a₂ : ℚ_[p.val])*z^2*w z +
        (W.a₃ : ℚ_[p.val])*(w z)^2 + (W.a₄ : ℚ_[p.val])*z*(w z)^2 + (W.a₆ : ℚ_[p.val])*(w z)^3) →
      ∃ L : ℚ_[p.val] → ℚ_[p.val], AnalyticAt ℚ_[p.val] L 0 ∧ L 0 = 0 ∧ deriv L 0 = 1 ∧
        (∀ᶠ z in 𝓝[≠] 0, deriv L z = deriv (fun s => s / w s) z /
          (-2 / w z + (W.a₁ : ℚ_[p.val])*z / w z + W.a₃)) ∧
        (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
          L (t (z.1 + z.2)) = L (t z.1) + L (t z.2))

def rankAdditionSource : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes), W.Δ ≠ 0 →
    letI := rankProjectiveTopology W p
    Continuous (fun a : bernardiFibre W p × bernardiFibre W p => a.1 + a.2)

theorem rankLongPrimitive (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (source : rankLongSource) :
    letI := rankProjectiveTopology W p
    ∀ [IsTopologicalAddGroup (bernardiFibre W p)],
    BernardiOrigin W p.val →
    ∀ (u : ℚ_[p.val] → bernardiFibre W p) (w : ℚ_[p.val] → ℚ_[p.val]),
    (
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      Tendsto u (𝓝 0) (𝓝 0) ∧ (∀ᶠ A in 𝓝 0, u (t A) = A) ∧
      (∀ᶠ z in 𝓝 0, t (u z) = z) ∧
      (∀ᶠ z in 𝓝 0, w z = -(bernardiActualY W p.val (u z))⁻¹) ∧
      AnalyticAt ℚ_[p.val] w 0 ∧ w 0 = 0) → ∃ log root : ℚ_[p.val] → ℚ_[p.val],
      let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])
      let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
        (bernardiActualY W p.val A)
      AnalyticAt ℚ_[p.val] log 0 ∧ log 0 = 0 ∧ Tendsto root (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, root t = t^3 + E.a₂*t^2*root t + E.a₄*t*root t^2 + E.a₆*root t^3) ∧
      (∀ᶠ t in 𝓝 0, deriv log t * (1-E.a₂*t^2-2*E.a₄*t*root t-3*E.a₆*(root t)^2) = 1) ∧
      (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        log (T (z.1 + z.2)) = log (T z.1) + log (T z.2)) := by
  letI := rankProjectiveTopology W p
  intro inst origin u w param
  have eq := rankParamEquation W p u w param origin
  have hw := param.2.2.2.2.1
  have hz := param.2.2.2.2.2
  obtain ⟨L,hl,h0,h1,hd,ha⟩ := source W p hW w hw hz eq
  have der := rankStandardDifferential (W.map (Int.castRingHom ℚ_[p.val])) w L hw hz eq h1 hd
  exact rankStandardPrimitive W p origin u w L param ⟨hl,h0,der,ha⟩

#print axioms rankLongPrimitive
end Q484.Height

