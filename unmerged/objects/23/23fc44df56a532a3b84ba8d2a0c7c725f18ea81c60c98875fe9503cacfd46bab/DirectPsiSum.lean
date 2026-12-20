import Q484.SignedFull.DirectPsiInput
import Q484.SignedFull.DirectFinalJetPostBudget
namespace Q484.Signed.Direct
open Q484.Mixed Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Arch Q484.Crystal MvPowerSeries
noncomputable section
variable {F V K Y T : Type} [Field F] [NormedField K] [IsUltrametricDist K]
  [DecidableEq Y] {n L : ℕ}
def psiJet (L : ℕ) (A : Y → MvPowerSeries (Fin n) K) :=
  productJet L (fun t k => coeff (Finsupp.equivFunOnFinite.symm k) (A t))
theorem psiJet_sum (L : ℕ) (s : Finset T) (A : T → Y → MvPowerSeries (Fin n) K)
    (a b : JetIndex n L × Y) :
    psiJet L (fun t => ∑ i ∈ s, A i t) a b = ∑ i ∈ s, psiJet L (A i) a b := by
  simp only [psiJet, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, map_sum]
  have aux (p : Prop) [Decidable p] (f : T → K) :
      (if p then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if p then f i else 0 := by
    by_cases h : p <;> simp [h]
  apply aux
def psiJetEstimate (φ : F →+* K) (x : V → K) (L : ℕ) (ε : ℝ)
    (A : Y → MvPowerSeries (Fin n) K)
    (P : Matrix (JetIndex n L × Y) (JetIndex n L × Y) (MvPolynomial V F)) :=
  ∀ a b, ‖psiJet L A a b - MvPolynomial.eval₂Hom φ x (P a b)‖ ≤ ε

theorem psiJetEstimate_sum (φ : F →+* K) (x : V → K) (L : ℕ) {ε : ℝ}
    (he : 0 ≤ ε) (s : Finset T) (A : T → Y → MvPowerSeries (Fin n) K)
    (P : T → Matrix (JetIndex n L × Y) (JetIndex n L × Y) (MvPolynomial V F))
    (ha : ∀ i ∈ s, psiJetEstimate φ x L ε (A i) (P i)) :
    psiJetEstimate φ x L ε (fun t => ∑ i ∈ s, A i t) (∑ i ∈ s, P i) := by
  intro a b
  rw [psiJet_sum, Matrix.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he (fun i hi => ha i hi a b)
#print axioms psiJetEstimate_sum
end
end Q484.Signed.Direct

