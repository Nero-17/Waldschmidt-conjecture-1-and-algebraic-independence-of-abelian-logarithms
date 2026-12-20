import Q484.MixedFull.TrueRowJoint

namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed Q484.QuantTheta MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
variable {F V S X : Type} [Field F] [NumberField F] [Fintype V] {d J N M : ℕ}

theorem chosenJetJoint (a b : S → X → (Fin d → ℕ) → F)
    (P Q : S → X → (Fin d → ℕ) → MvPolynomial V F)
    {A B C D : ℝ}
    (ha : ∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ a u x k = z) A)
    (hb : ∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ b u x k = z) B)
    (hp : ∀ x u k, (∑ i, k i) ≤ J → (P u x k).totalDegree ≤ N)
    (hq : ∀ x u k, (∑ i, k i) ≤ J → (Q u x k).totalDegree ≤ M)
    (hP : ∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ ∃ m, (P u x k).coeff m = z) C)
    (hQ : ∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ ∃ m, (Q u x k).coeff m = z) D) :
    (∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ jetConvolution (a u x) (b u x) k = z)
      (A+B+Real.log ((Fintype.card (JetIndex d (J+1)):ℝ)+1))) ∧
    ∀ x, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ ∃ m, (jetConvolution (P u x) (Q u x) k).coeff m = z)
      (C+D+Real.log (((Fintype.card (JetIndex d (J+1)):ℝ)+1)*((N:ℝ)+1)^Fintype.card V)) := by
  constructor
  · intro x
    refine (trueRowJoint (fun u => a u x) (fun u => b u x) (ha x) (hb x)).mono ?_ le_rfl
    rintro _ ⟨u,k,hk,rfl⟩
    exact ⟨u,k,hk,(),rfl⟩
  · exact fun x => rowConvolutionJoint (fun u => P u x) (fun u => Q u x) (hp x) (hq x) (hP x) (hQ x)
#print axioms chosenJetJoint
end Q484.HeightGrid

