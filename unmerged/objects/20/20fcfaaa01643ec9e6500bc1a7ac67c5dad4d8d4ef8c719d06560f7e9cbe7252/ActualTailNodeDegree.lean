import Q484.MixedFull.MixedGridPolynomial
import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.MarkedWeight
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Criterion Q484.PositiveSection Q484.Spread Q484.Division MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
theorem actual_tail_poly_degree (χ : T → ℤ) (t : Fin l) (weight : Fin l → F)
    (k : Fin l → ℕ) (hk : (∑ s, k s) ≤ J) :
    (Q484.Mixed.jetConvolution
      (fun j : Fin l → ℕ => mixedGridPolynomial e h C D label y A (max J (∑ s, j s)) q j)
      (correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul χ t
        (markedWeight (Fin n) χ t weight) A) k).totalDegree ≤ 2*(A+J)+A+(A+J) := by
  have hle (i : Fin l → ℕ) (hi : i ≤ k) : (∑ s, i s) ≤ J :=
    (Finset.sum_le_sum (fun s _ => hi s)).trans hk
  apply Q484.Mixed.jetConvolution_degree
  · intro i hi
    rw [max_eq_left (hle i hi)]
    exact mixedGridPolynomial_degree e h C D label y A J q i
  · intro i hi
    simpa only [Nat.mul_one] using correctedTorusJet_degree (I := Fin n) y.1.val N
      (label y.2.1).2.toMul χ t (markedWeight (Fin n) χ t weight) A i (hle i hi)
      (markedWeight_degree (I := Fin n) χ t weight)

end
end Q484.Mixed
