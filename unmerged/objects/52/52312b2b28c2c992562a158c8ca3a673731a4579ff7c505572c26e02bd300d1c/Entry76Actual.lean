import Q484.Katz.Entry76Orbits
import Q484.Katz.Entry76Zero
import Q484.Katz.Entry76ValuesReal
import Q484.Katz.Entry76Formula
import Q484.Katz.Entry76Separation
import Q484.Katz.Entry76Special

namespace Q484.Katz.ModelData
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

theorem entry76_actual (hp : 5 ≤ p)
    (windows : G.entry76Windows) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex p) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (realize : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic],
      ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ a : R W, ∀ x ∈ D, act W a x = f x)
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
    ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k → ¬ geometricIsogeny j k := by
  letI : IsAlgClosed (algebraicClosure ℚ (PadicComplex p)) :=
    (IsAlgClosed.algebraicClosure_eq_bot_iff _ (PadicComplex p)).mp
      (algebraicClosure.algebraicClosure_eq_bot ℚ (PadicComplex p))
  have hf := G.entry76_formula hp formula
  have horb := entry76_orbits (K:=(PadicComplex p)) (F:=(algebraicClosure ℚ (PadicComplex p))) G windows
  have classify {j : (PadicComplex p)} (hz : G.family.zeroAt j) : j = 0 ∨ j = 1728 ∨ Transcendental ℚ j :=
    G.entry76_zero_classification hf (fun x y ha => (horb x y ha).1) R act realize sb83 hz
  refine ⟨?_,G.entry76_zeros,fun _ => classify,fun _ _ hj hk hne =>
    G.entry76_geometric_separation (fun {_} => classify) sb810 sb86 hj hk hne⟩
  intro W _ u h₁ h₂ h₃ h₄ h₆ hu ho hn
  exact G.entry76_values_real hf horb W u h₁ h₂ h₃ h₄ h₆ hu R act
    (fun V _ _ => realize V) ho hn

#print axioms entry76_actual
end Q484.Katz.ModelData
