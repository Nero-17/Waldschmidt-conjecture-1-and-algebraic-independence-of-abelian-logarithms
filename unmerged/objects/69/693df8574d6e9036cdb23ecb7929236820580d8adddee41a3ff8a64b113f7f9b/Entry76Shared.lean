import Q484.Katz.Entry76IdealFamily
import Q484.Katz.Entry76PureOrbit
import Q484.Katz.Entry77Shift

namespace Q484.Katz.ModelData
section
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

local instance entry76SharedClosed (q : ℕ) [Fact q.Prime] :
    IsAlgClosed (algebraicClosure ℚ (PadicComplex q)) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff _ (PadicComplex q)).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ (PadicComplex q))

def entry76Shared : Prop := ∀ x y, G.family.admissible x y →
  ∃ (B : Matrix (Fin 2) (Fin 2) (PadicComplex p))
    (A : Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ (PadicComplex p))),
    Entry77Pure (algebraicClosure ℚ (PadicComplex p)) p B ∧
      B * (G.frobenius (shortModel x y)).transpose =
        A.map (algebraMap (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p)) * B

theorem entry76_shared_ideals (src : G.entry76Shared) : G.entry76Ideals :=
  by
    intro x y ha
    obtain ⟨B,A,hB,comm⟩ := src x y ha
    have ho : G.ordinary (shortModel x y) := ha.2.2.2.1
    have hu : IsUnit B.det := by rw [(Entry77Pure.ideal _ _ hB).1]; exact isUnit_one
    refine ⟨_,_,hB.plain A ?_ ho.2.2.1 ho.2.2.2⟩
    rw [Matrix.mul_assoc, ← comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hu, Matrix.one_mul]

theorem entry76_shared (hp : 5 ≤ p)
    (src : G.entry76Shared) (formula : G.Mohajer71)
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
  G.entry76_ideal_family hp (G.entry76_shared_ideals src) formula R act geometry sb83 sb810 sb86
#print axioms entry76_shared
end

open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_shared_disc
    (src : G.entry76Shared) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_ideal_disc (G.entry76_shared_ideals src) formula R act geometry sb83 example77
#print axioms entry76_shared_disc
end Q484.Katz.ModelData
