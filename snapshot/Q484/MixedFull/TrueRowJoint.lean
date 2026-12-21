import Q484.QuantFull.RowConvolution
namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.QuantTheta MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {F Ω : Type} [Field F] [NumberField F] {d J : ℕ}

private theorem trueConstJoint (a : Ω → (Fin d → ℕ) → F) {H : ℝ}
    (ha : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u j = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ m : Empty →₀ ℕ,
      (C (a u j)).coeff m = z) H := by
  refine ha.mono ?_ le_rfl
  rintro _ ⟨u,j,hj,m,rfl⟩
  have hm : m = 0 := by ext i; exact i.elim
  exact ⟨u,j,hj,by simp [hm]⟩

theorem trueRowJoint (a b : Ω → (Fin d → ℕ) → F) {H₁ H₂ : ℝ}
    (ha : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u j = z) H₁)
    (hb : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ b u j = z) H₂) :
    jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ ∃ _ : Unit,
      jetConvolution (a u) (b u) k = z)
      (H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)) := by
  have h := rowConvolutionJoint (V := Empty) (D₁ := 0) (D₂ := 0)
    (fun u j => C (a u j)) (fun u j => C (b u j))
    (by intros; simp) (by intros; simp) (trueConstJoint a ha) (trueConstJoint b hb)
  refine h.mono ?_ (by simp)
  rintro _ ⟨u,k,hk,_,rfl⟩
  refine ⟨u,k,hk,0,?_⟩
  have e : jetConvolution (fun j => C (a u j)) (fun j => C (b u j)) k =
      (C (jetConvolution (a u) (b u) k) : MvPolynomial Empty F) := by
    simp only [jetConvolution, map_sum, map_mul]
  rw [e]
  simp

#print axioms trueRowJoint
end Q484.Mixed
