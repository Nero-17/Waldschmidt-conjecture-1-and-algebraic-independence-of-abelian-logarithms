import Q484.Katz.Entry76Values
import Q484.Katz.ChartTransfer
namespace Q484.Katz.ModelData
open Q484.Crystal WeierstrassCurve

variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed F]
  (G : ModelData F K)

theorem entry76_values_real (hf : G.formula)
    (horb : ∀ x y, G.family.admissible x y →
      KatzOrbit F (G.frobenius (shortModel x y)) ∧
      (G.frobenius (shortModel x y)).trace = algebraMap F K (G.lift (shortModel x y)).trace ∧
      (G.frobenius (shortModel x y)).det = algebraMap F K (G.lift (shortModel x y)).det)
    (W : WeierstrassCurve K) [W.IsElliptic] (u : Kˣ)
    (h₁ : IsAlgebraic ℚ W.a₁) (h₂ : IsAlgebraic ℚ W.a₂)
    (h₃ : IsAlgebraic ℚ W.a₃) (h₄ : IsAlgebraic ℚ W.a₄)
    (h₆ : IsAlgebraic ℚ W.a₆) (hu : IsAlgebraic ℚ (u : K))
    (R : WeierstrassCurve K → Type*) [∀ V, Ring (R V)]
    (act : ∀ V, R V →+* AddMonoid.End V.toAffine.Point)
    (realize : ∀ (V : WeierstrassCurve K) [V.IsElliptic], V.j = W.j →
      ∀ (f : AddMonoid.End V.toAffine.Point) (D : Set V.toAffine.Point),
      Dᶜ.Finite → regularOn V f D → ∃ a : R V, ∀ x ∈ D, act V a x = f x)
    (ho : ∀ (V : WeierstrassCurve K) [V.IsElliptic], V.j = W.j → G.ordinary V)
    (hn : ∀ (V : WeierstrassCurve K) [V.IsElliptic], V.j = W.j →
      Function.Surjective (Int.cast : ℤ → R V)) :
    ∃ (e : VariableChange K) (x y : K), e.u = u ∧ e • W = shortModel x y ∧
      independentValues F (G.frobenius (e • W)) (G.value (e • W)) := by
  refine G.entry76_normalized_values hf horb W u h₁ h₂ h₃ h₄ h₆ hu
    (fun e => ho _ (variableChange_j W e)) ?_
  intro e
  have hj := variableChange_j W e
  exact scalars_of_end_ring _ (act _) (realize _ hj) (hn _ hj)

#print axioms entry76_values_real
end Q484.Katz.ModelData
