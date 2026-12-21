import Q484.MixedFull.TorusJetPolynomial
import Q484.MixedFull.ProductCharacter
import Q484.PositiveSection.ZeroJetConvolution

namespace Q484.Mixed
open MvPolynomial Q484.Local Q484.AddChange Q484.PositiveSection Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem torusJetPolynomialEnvelope {F I T Ω G : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype T] {d : ℕ}
    (J cut N D : ℕ) (A H : ℝ) (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ)
    (W : Ω → G → Fin d → MvPolynomial (I ⊕ T) F)
    (hN : 0 < N) (hrow : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F) ^ N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D)
    (hW : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (∏ i, (W u y i ^ k i * C (((k i).factorial : F)⁻¹))).coeff m = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (torusJetPolynomial I (row y) N (ζ y) (χ u) (W u y) k cut).coeff m = z)
      ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) + H +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T))) := by
  let X := Ω × G × {k : Fin d → ℕ // (∑ i, k i) ≤ J}
  let P := fun (x : X) (j : Fin (cut+1)) =>
    characterLayer I (row x.2.1) N (ζ x.2.1) (χ x.1) j.val
  let Q := fun (x : X) (_ : Fin (cut+1)) =>
    ∏ i, (W x.1 x.2.1 i ^ x.2.2.val i * C (((x.2.2.val i).factorial : F)⁻¹))
  have hp : ∀ x j, (P x j).totalDegree ≤ cut :=
    fun x j => (characterLayer_degree _ _ _ _ _).trans (Nat.le_of_lt_succ j.isLt)
  have hq : ∀ x j, (Q x j).totalDegree ≤ J * D := by
    intro x j
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.mul_le_mul_right D x.2.2.property))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hw _ _ _))
  have hP : jointEnvelope (K := F) (fun z => ∃ x j m, (P x j).coeff m = z)
      (Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) := by
    refine (characterEnvelope (F := F) I T cut N hN A).mono ?_ le_rfl
    rintro _ ⟨x,j,m,rfl⟩
    exact ⟨_,_,hrow x.2.1,Nat.le_of_lt_succ j.isLt,_,_,hζ x.2.1,hχ x.1,m,rfl⟩
  have hQ : jointEnvelope (K := F) (fun z => ∃ x j m, (Q x j).coeff m = z) H := by
    refine hW.mono ?_ le_rfl
    rintro _ ⟨x,j,m,rfl⟩
    exact ⟨x.1,x.2.1,x.2.2.val,x.2.2.property,m,rfl⟩
  refine (zeroJetJointConvolution P Q cut (J * D) _ _ hp hq hP hQ).2.mono ?_ le_rfl
  rintro _ ⟨u,y,k,hk,m,rfl⟩
  refine ⟨(u,y,⟨k,hk⟩),m,?_⟩
  simp only [P,Q,torusJetPolynomial,jetCut,Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]

end Q484.Mixed
