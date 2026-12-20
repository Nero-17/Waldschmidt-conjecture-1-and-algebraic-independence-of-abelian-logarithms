import Q484.Katz.Entry76Eleven
import Q484.Katz.Entry76Orbits
import Q484.Katz.Entry76Formula
import Q484.Katz.Entry76Frob
namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_example
    (windows : G.entry76Windows) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (realize : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ a : R W, ∀ x ∈ D, act W a x = f x)
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (trace : G.goodReductionTrace11)
    (example77 : ∃! j : ℚ_[11], G.elevenZeroAt j) :
    ∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j := by
  have h := G.entry76_orbits windows
  exact G.entry76_eleven (G.entry76_formula (by decide) formula) (fun x y hx => (h x y hx).1)
    R act realize sb83 (G.frob11_of_goodReductionTrace trace) example77

#print axioms entry76_example
end Q484.Katz.ModelData
