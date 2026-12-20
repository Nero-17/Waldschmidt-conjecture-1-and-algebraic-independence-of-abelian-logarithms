import Q484.HeightFull.MarkedRatioRows
import Q484.AddChange.Weighted
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection
open scoped Classical
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {J : I → Type}

theorem markedVectorRows (a : Values (F := F) J) (n : ℕ) (hn : 0 < n)
    (M : I → ℕ) (d C : I → ℝ) (hM : ∀ t, 0 < M t) (hd : ∀ t, 0 ≤ d t) (hC : ∀ t, 0 ≤ C t)
    (l : FinitePlace F → ℝ) (u : InfinitePlace F → ℝ)
    (hl : ∀ v, 0 ≤ l v) (hu : ∀ v, 0 ≤ u v)
    (bounds : (∀ (v : FinitePlace F) t, v (a.B t) ≤ Real.exp
        (Real.log ((v (M t:F))⁻¹) + d t * (l v +
          (Real.log ((v (M t:F))⁻¹) + Real.log ((v (n:F))⁻¹))))) ∧
      (∀ (v : InfinitePlace F) t, ‖v.embedding (a.B t)‖ ≤ Real.exp (C t + d t * u v)))
    {B H : ℝ} (hb : ∀ s, coefficientCost s l u ≤ B)
    (hcost : ∀ t, Real.log (M t) + C t + d t * (B + (Real.log (M t) + Real.log n)) ≤ H) :
    jointEnvelope (fun z => ∃ t, a.B t = z) (Fintype.card I * H) := by
  have each (t : I) : jointEnvelope (fun z => a.B t = z) H := by
    refine ⟨fun v => Real.log ((v (M t:F))⁻¹) + d t * (l v +
      (Real.log ((v (M t:F))⁻¹) + Real.log ((v (n:F))⁻¹))), fun v => C t + d t * u v,
      fun v => add_nonneg (integerLog_nonneg _ v) (mul_nonneg (hd t)
        (add_nonneg (hl v) (add_nonneg (integerLog_nonneg _ v) (integerLog_nonneg _ v)))),
      fun v => add_nonneg (hC t) (mul_nonneg (hd t) (hu v)),?_,?_,?_⟩
    · rintro v _ rfl
      exact bounds.1 v t
    · rintro v _ rfl
      exact bounds.2 v t
    · intro s
      refine (weighted s l u (M t) n (hM t) hn (d t) (C t) (hd t)).trans ?_
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hb s) le_rfl)
        (hd t))).trans (hcost t)
  simpa using jointEnvelope_union (family := fun t z => a.B t = z) each Finset.univ

#print axioms markedVectorRows
end Q484.HeightFull
