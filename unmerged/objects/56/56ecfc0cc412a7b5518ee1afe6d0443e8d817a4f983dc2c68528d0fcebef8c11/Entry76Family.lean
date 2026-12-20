import Q484.Katz.Entry76External
import Q484.Katz.Entry76Source
import Q484.Katz.Entry76ReferenceActual

namespace Q484.Katz.ModelData
section
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

def entry76Sources : Prop := ∀ x y, G.family.admissible x y →
  Entry76Source (G.lift (shortModel x y)) (G.frobenius (shortModel x y))

theorem entry76_windows (sources : G.entry76Sources) : G.entry76Windows :=
  fun x y h => (sources x y h).window

theorem entry76_family (hp : 5 ≤ p)
    (sources : G.entry76Sources) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex p) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (sb810 : ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k →
      geometricIsogeny j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (sb86 : ¬ geometricIsogeny (0 : (PadicComplex p)) 1728 ∧ ¬ geometricIsogeny (1728 : (PadicComplex p)) 0) :
    (∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic] (u : (PadicComplex p)ˣ),
      IsAlgebraic ℚ W.a₁ → IsAlgebraic ℚ W.a₂ → IsAlgebraic ℚ W.a₃ →
      IsAlgebraic ℚ W.a₄ → IsAlgebraic ℚ W.a₆ → IsAlgebraic ℚ (u : (PadicComplex p)) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j → G.ordinary V) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j →
        Function.Surjective (Int.cast : ℤ → R V)) →
      ∃ (e : VariableChange (PadicComplex p)) (x y : (PadicComplex p)), e.u = u ∧ e • W = shortModel x y ∧
        independentValues (K:=(PadicComplex p)) (algebraicClosure ℚ (PadicComplex p)) (G.frobenius (e • W)) (G.value (e • W))) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j ↔ G.ordinary (entry76Curve j) ∧ G.value (entry76Curve j) = 0) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j → j = 0 ∨ j = 1728 ∨ Transcendental ℚ j) ∧
    ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k → ¬ geometricIsogeny j k :=
  G.entry76_external hp (G.entry76_windows sources) formula R act geometry sb83 sb810 sb86
#print axioms entry76_family
end

open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_example_family
    (sources : G.entry76Sources) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (trace : G.entry76TraceInput)
    (example77 : ∃! j : ℚ_[11], G.elevenZeroAt j) :
    ∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_example_external (G.entry76_windows sources) formula R act geometry sb83 trace example77
#print axioms entry76_example_family
end Q484.Katz.ModelData
