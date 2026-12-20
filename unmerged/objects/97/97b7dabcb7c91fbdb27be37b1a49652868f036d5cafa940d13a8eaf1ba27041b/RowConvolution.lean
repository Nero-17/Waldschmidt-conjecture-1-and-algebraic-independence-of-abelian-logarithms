import Q484.MixedFull.CorrectedArch
import Q484.MixedFull.JetConvolutionEnvelope
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Smooth MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F V Ω : Type} [Field F] [NumberField F] {d J : ℕ}

private theorem rowSum {ι : Type} (l : FinitePlace F) (s : Finset ι) (f : ι → F)
    {B : ℝ} (h : 0 ≤ B) (hf : ∀ i ∈ s, l (f i) ≤ B) : l (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max l _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

theorem rowConvolutionFinite (l : FinitePlace F) (P Q : (Fin d → ℕ) → MvPolynomial V F)
    {A B : ℝ} (hP : ∀ i, (∑ t, i t) ≤ J → ∀ m, l ((P i).coeff m) ≤ A)
    (hQ : ∀ i, (∑ t, i t) ≤ J → ∀ m, l ((Q i).coeff m) ≤ B)
    (k : Fin d → ℕ) (hk : (∑ t, k t) ≤ J) (m : V →₀ ℕ) :
    l ((jetConvolution P Q k).coeff m) ≤ A*B := by
  have hA := (NonnegHomClass.apply_nonneg l _).trans (hP k hk 0)
  have hB := (NonnegHomClass.apply_nonneg l _).trans (hQ k hk 0)
  rw [jetConvolution,coeff_sum]
  refine rowSum l _ _ (mul_nonneg hA hB) ?_
  intro i hi
  have hs : (∑ t, (k-i) t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => Nat.sub_le (k t) (i t))).trans hk
  have ht : (∑ t, i t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => (Finset.mem_Iic.mp hi) t)).trans hk
  conv_lhs => rw [MvPolynomial.as_sum (P (k-i)), Finset.sum_mul, coeff_sum]
  refine rowSum l _ _ (mul_nonneg hA hB) ?_
  intro n _
  rw [coeff_monomial_mul']
  split
  · rw [map_mul]
    exact mul_le_mul (hP _ hs n) (hQ i ht _) (NonnegHomClass.apply_nonneg _ _) hA
  · rw [map_zero]
    exact mul_nonneg hA hB

theorem rowConvolutionJoint [Fintype V] (P Q : Ω → (Fin d → ℕ) → MvPolynomial V F)
    {D₁ D₂ : ℕ} {H₁ H₂ : ℝ}
    (hp : ∀ u j, (∑ i, j i) ≤ J → (P u j).totalDegree ≤ D₁)
    (hq : ∀ u j, (∑ i, j i) ≤ J → (Q u j).totalDegree ≤ D₂)
    (hP : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ m, (P u j).coeff m = z) H₁)
    (hQ : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ m, (Q u j).coeff m = z) H₂) :
    jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ ∃ m,
      (jetConvolution (P u) (Q u) k).coeff m = z)
      (H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card V)) := by
  have h := jetConvolutionEnvelope (J := J) (fun u (_ : Unit) => P u) (fun u _ => Q u)
    D₁ D₂ H₁ H₂ (fun u _ => hp u) (fun u _ => hq u)
    (hP.mono (by rintro z ⟨u,_,j,hj,a⟩; exact ⟨u,j,hj,a⟩) le_rfl)
    (hQ.mono (by rintro z ⟨u,_,j,hj,a⟩; exact ⟨u,j,hj,a⟩) le_rfl)
  refine h.mono ?_ le_rfl
  rintro z ⟨u,k,hk,a⟩
  exact ⟨u,(),k,hk,a⟩

#print axioms rowConvolutionFinite
#print axioms rowConvolutionJoint
end Q484.QuantTheta
