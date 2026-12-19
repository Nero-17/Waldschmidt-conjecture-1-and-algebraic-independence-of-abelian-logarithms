import Q484.HeightComplex.FactorAll
import Q484.HeightFull.MarkedProjection

noncomputable section
namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]

def markedLinear (A₀ : ℂ) (B : I → ℂ) (h : ∀ i, K i → ℤ) (q : ∀ i, K i → ℂ) :
    MvPolynomial (Unit × MarkedProjection.P K) ℂ :=
  C A₀ * X (MarkedProjection.x₀ K) +
    ∑ i, C (adjustedB (B i) (h i) (q i)) * X (MarkedProjection.b K i)

def markedToric (h : ∀ i, K i → ℤ) : MvPolynomial (Unit × MarkedProjection.P K) ℂ :=
  ∏ i, torusPoly (MarkedProjection.y K i) (MarkedProjection.yinv K i) (h i)

theorem markedLinear_cost (A₀ : ℂ) (B : I → ℂ) (h : ∀ i, K i → ℤ) (q : ∀ i, K i → ℂ) :
    (markedLinear A₀ B h q).totalDegree ≤ 1 ∧
    simplexMass (markedLinear A₀ B h q) ≤ ‖A₀‖ + ∑ i, ‖adjustedB (B i) (h i) (q i)‖ := by
  have deg (a : ℂ) (j : Unit × MarkedProjection.P K) :
      (C a * X j).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    simp
  have mass (a : ℂ) (j : Unit × MarkedProjection.P K) :
      simplexMass (C a * X j) ≤ ‖a‖ :=
    (simplexMass_mul _ _).trans ((mul_le_of_le_one_right (simplexMass_nonneg _)
      (simplexMass_X _)).trans (simplexMass_C _))
  unfold markedLinear
  exact ⟨(totalDegree_add _ _).trans (max_le (deg _ _) (totalDegree_finsetSum_le
    fun _ _ => deg _ _)), (simplexMass_add _ _).trans (add_le_add (mass _ _)
      ((simplexMass_sum _ _).trans (Finset.sum_le_sum fun _ _ => mass _ _)))⟩

theorem markedFactor (A₀ : ℂ) (A B z t ζ : I → ℂ) (h : ∀ i, K i → ℤ)
    (q F γ : ∀ i, K i → ℂ) (hne : ∀ i j, F i j ≠ 0)
    (a : MarkedProjection.Values (F := ℂ) K)
    (hb : ∀ i, a.B i = t i - ζ i)
    (hy : ∀ i j, a.Y i j = torusY (F i) (q i) (γ i) (t i) j) :
    let v := MarkedProjection.ratio (MarkedProjection.point True a)
    (markedToric h).totalDegree ≤ (∑ i, ∑ j, (h i j).natAbs) ∧
    simplexMass (markedToric h) ≤ 1 ∧
    eval v (markedToric h) * (∏ i, elliptic (A i) (B i) (h i) (q i) (F i) (z i) (ζ i)) *
      Complex.exp (eval v (markedLinear A₀ B h q)) =
    Complex.exp (A₀ * a.X + ∑ i, (A i * z i + B i * t i + ∑ j, (h i j : ℂ) * γ i j)) := by
  intro v
  obtain ⟨hx,hb₀,_,_,_,hy₀,hi⟩ := MarkedProjection.generators a
    ((MarkedProjection.valid True a).mpr trivial)
  obtain ⟨hd,hm,he⟩ := factor_character_poly (A₀ * a.X) A B z t ζ h q F γ hne
    (MarkedProjection.y K) (MarkedProjection.yinv K) v
    (fun i j => (hy₀ i j).trans (hy i j)) (fun i j => (hi i j).trans (congrArg Inv.inv (hy₀ i j).symm))
  refine ⟨hd,hm,?_⟩
  rw [he, Finset.prod_mul_distrib]
  have hv : eval v (markedLinear A₀ B h q) =
      A₀ * a.X + ∑ i, adjustedB (B i) (h i) (q i) * (t i - ζ i) := by
    simp only [markedLinear, map_add, map_mul, map_sum, eval_C, eval_X, v, hx, hb₀, hb]
  rw [hv, Complex.exp_add, Complex.exp_sum]
  unfold markedToric
  ring

#print axioms markedFactor
end Q484.Height
