import Q484.Katz.Entry77JetTargetField
import Q484.SignedFull.DirectFinalJetFieldMass
import Q484.SignedFull.DirectFinalJetPolynomialMass
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.HeightGrid Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra L F]
    (σ : F →ₐ[ℚ] ℂ) {d : ℕ}
private theorem entry77JetBranchMass {V : Type} (a a' : V) (P Q : MvPolynomial V F)
    (b : Fin 3) (z : F) {H B : ℝ} (hb : 0 ≤ B) (hs : ‖σ z‖ ≤ B)
    (hp : nodeMass σ 1 P ≤ H) (hq : nodeMass σ 1 Q ≤ H) :
    nodeMass σ 1 (if b = 0 then X a' * P else if b = 1 then (C (6:F)*X a^2-C z)*P else X a*P+Q)
      ≤ (6+B)*H := by
  let μ := fun p : MvPolynomial V F => nodeMass σ 1 p
  have hH := (nodeMass_pos₀ _ _ _).trans hp
  have mul {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p*q) ≤ a*b :=
    (gridNodeMul σ _ _).trans (mul_le_mul hp hq (nodeMass_pos₀ _ _ _) ((nodeMass_pos₀ _ _ _).trans hp))
  have sub {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p-q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_sub] at *
    exact (simplexMass_sub _ _).trans (add_le_add hp hq)
  have add {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p+q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_add] at *
    exact (simplexMass_add _ _).trans (add_le_add hp hq)

  have hv (v : V) : μ (X v) ≤ 1 := by
    rw [show μ (X v) = _ from gridNodeSimplex σ _,map_X]
    exact simplexMass_X _
  split
  · exact (mul (hv _) hp).trans (mul_le_mul_of_nonneg_right (by linarith) hH)
  split
  · rw [pow_two]
    have h6 : μ (C (6:F)) ≤ 6 := (gridNodeConst σ (6:F)).trans (by rw [map_ofNat]; norm_num)
    exact (mul (sub (mul h6 (mul (hv _) (hv _))) ((gridNodeConst σ z).trans hs)) hp).trans (by simp)
  · exact (add (mul (hv _) hp) hq).trans (by nlinarith)


theorem entry77JetVelocityMass (a : Frame Entry77Labels L) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ i, ‖σ (algebraMap L F (a.z i))‖ ≤ A)
    (ht : ∀ i, ‖σ (algebraMap L F (a.t i))‖ ≤ A) (i : Entry77Axes) (b : Fin 2) :
    nodeMass σ 1 (entry77JetVelocity a i b) ≤ 2*A := by
  let u := ![algebraMap L F (a.z i),algebraMap L F (a.t i)]
  have hu (r : Fin 2) : ‖σ (u r)‖ ≤ A := by
    fin_cases r
    · exact hz i
    · exact ht i
  unfold entry77JetVelocity
  dsimp only
  split
  · exact (gridNodeConst σ _).trans ((hu b).trans (by linarith))
  rw [gridNodeSimplex,map_sum]
  refine (simplexMass_sum _ _).trans ?_
  have hh (r : Fin 2) :
      simplexMass (MvPolynomial.map σ.toRingHom (X (Sum.inr (b,r) : Entry77Aug) * C (u r))) ≤ A := by
    rw [map_mul,map_X,map_C]
    exact (simplexMass_mul _ _).trans ((mul_le_mul (simplexMass_X _) ((simplexMass_C _).trans (hu r))
      (simplexMass_nonneg _) zero_le_one).trans (by simp))
  rw [Fin.sum_univ_two,two_mul]
  exact add_le_add (hh 0) (hh 1)

theorem entry77JetTargetFieldMass (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    {A G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hs : ∀ j, ‖σ (algebraMap L F (a j).scalar)‖ ≤ A)
    (hz : ∀ j i, ‖σ (algebraMap L F ((a j).z i))‖ ≤ A)
    (ht : ∀ j i, ‖σ (algebraMap L F ((a j).t i))‖ ≤ A)
    (hg : ∀ i, ‖σ (algebraMap L F (g₂ i))‖ ≤ G) (j : Fin d) (t : Entry77Aug) :
    nodeMass σ 1 (entry77JetTargetField g₂ a j t) ≤ (6+G)*(2*A) := by
  have h0 : nodeMass σ 1 (0 : MvPolynomial Entry77Aug F) ≤ (6+G)*(2*A) := by
    simp only [nodeMass,support_zero,Finset.sum_empty]
    positivity
  rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,l⟩,_⟩)⟩|_
  · exact h0
  · exact (gridNodeConst σ _).trans ((hs j).trans (by nlinarith))
  · have hhalf : ‖σ (algebraMap L F (g₂ i)/2)‖ ≤ G := by
      rw [map_div₀,map_ofNat,norm_div]
      norm_num
      linarith [hg i]
    have hv := entry77JetVelocityMass σ (a j) hA (hz j) (ht j) i
    have ans := entry77JetBranchMass (V:=Entry77Aug) σ (.inl (entry77JetSlot i 0))
      (.inl (entry77JetSlot i 1)) _ _
      (match i.1 with | none => entry77JetOrder r | some _ => r)
      (algebraMap L F (g₂ i)/2) hG hhalf (hv 0) (hv 1)
    rw [map_ofNat] at ans
    rcases i with ⟨_|i,t⟩ <;> simpa only [entry77JetTargetField] using ans
  · exact Empty.elim l
  · exact h0

#print axioms entry77JetTargetFieldMass
end Q484.Katz
