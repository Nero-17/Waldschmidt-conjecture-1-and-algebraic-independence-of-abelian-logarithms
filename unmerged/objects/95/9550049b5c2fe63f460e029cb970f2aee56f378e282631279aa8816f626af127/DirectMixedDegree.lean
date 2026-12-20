import Q484.MixedFull.MixedGridPolynomial
import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.MarkedWeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Criterion Q484.PositiveSection Q484.Spread Q484.Division MvPolynomial
set_option maxHeartbeats 2000000

theorem directMixedDegree {n dim l N : ℕ} [NeZero N] {T S : Type} [Fintype T]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,chart.U) → Γ(E.total.left,chart.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (A J : ℕ) (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (χ : S → T → ℤ) (t : Fin l) (weights : S → Fin l → ℤ) :
    let weight := fun u i => (weights u i : F)
    let poly := fun u (y : FullGrid (Fin n ⊕ T) N) => Q484.Mixed.jetConvolution
      (fun k : Fin l → ℕ => mixedGridPolynomial e h chart D label y A (max J (∑ s, k s)) (q u) k)
      (correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul (χ u) t
        (markedWeight (Fin n) (χ u) t (weight u)) A)
    ∀ u y k, (∑ i, k i) ≤ J → (poly u y k).totalDegree ≤ 4*A+3*J := by
  intro weight poly u y k hk
  have le (i : Fin l → ℕ) (hi : i ≤ k) : (∑ a, i a) ≤ J :=
    (Finset.sum_le_sum (fun a _ => hi a)).trans hk
  unfold poly
  rw [show 4*A+3*J = (2*(A+J)+A)+(A+J*1) by omega]
  refine jetConvolution_degree _ _ ?_ ?_
  · intro i hi
    rw [max_eq_left (le i hi)]
    exact mixedGridPolynomial_degree e h chart D label y A J (q u) i
  · intro i hi
    exact correctedTorusJet_degree _ _ _ _ _ _ _ _ (le i hi)
      (markedWeight_degree (χ u) t (weight u))

#print axioms directMixedDegree
end Q484.Mixed
