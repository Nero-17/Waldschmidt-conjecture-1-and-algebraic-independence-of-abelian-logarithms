import Q484.MixedFull.ProductJetEnvelope
namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
variable {F V Ω G : Type} [Field F] [NumberField F] [Fintype V] {d J : ℕ}

theorem jetConvolutionEnvelope
    (P Q : Ω → G → (Fin d → ℕ) → MvPolynomial V F)
    (D₁ D₂ : ℕ) (H₁ H₂ : ℝ)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hq : ∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ D₂)
    (hP : jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (P u y j).coeff m = z) H₁)
    (hQ : jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (Q u y j).coeff m = z) H₂) :
    jointEnvelope (K := F) (fun z => ∃ u y k, (∑ i, k i) ≤ J ∧ ∃ m,
      (jetConvolution (P u y) (Q u y) k).coeff m = z)
      (H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card V)) := by
  let T := Ω × G × JetIndex d (J+1)
  let R := fun (t : T) (i : JetIndex d (J+1)) =>
    if i.val ≤ t.2.2.val then P t.1 t.2.1 (t.2.2.val-i.val) else 0
  let S := fun (t : T) (i : JetIndex d (J+1)) => Q t.1 t.2.1 i.val
  have small (t : T) (i : JetIndex d (J+1)) :
      (∑ a, (t.2.2.val-i.val) a) ≤ J :=
    (Finset.sum_le_sum (fun a _ => Nat.sub_le (t.2.2.val a) (i.val a))).trans
      (Nat.lt_succ_iff.mp t.2.2.property)
  have hd : ∀ t i, (R t i).totalDegree ≤ D₁ := by
    intro t i
    unfold R
    split
    · exact hp _ _ _ (small t i)
    · simp
  have hR : jointEnvelope (K := F) (fun z => ∃ t i m, (R t i).coeff m = z) H₁ := by
    apply jointWithZero hP
    rintro _ ⟨t,i,m,rfl⟩
    unfold R
    split
    · exact Or.inr ⟨_,_,_,small t i,m,rfl⟩
    · simp
  have hS : jointEnvelope (K := F) (fun z => ∃ t i m, (S t i).coeff m = z) H₂ := by
    apply jointWithZero hQ
    rintro _ ⟨t,i,m,rfl⟩
    exact Or.inr ⟨t.1,t.2.1,i.val,Nat.lt_succ_iff.mp i.property,m,rfl⟩
  have env := (zeroJetJointConvolution R S D₁ D₂ H₁ H₂ hd
    (fun t i => hq _ _ _ (Nat.lt_succ_iff.mp i.property)) hR hS).2
  have he (t : T) : (∑ i, R t i * S t i) =
      jetConvolution (P t.1 t.2.1) (Q t.1 t.2.1) t.2.2.val := by
    simp only [R, S, ite_mul, zero_mul, ← Finset.sum_filter, jetConvolution]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      exact Subtype.ext h
    · intro i hi
      have h := Finset.mem_Iic.mp hi
      exact ⟨⟨i,lt_of_le_of_lt (Finset.sum_le_sum (fun a _ => h a)) t.2.2.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,rfl⟩
    · intro i hi
      rfl
  refine env.mono ?_ le_rfl
  rintro _ ⟨u,y,k,hk,m,rfl⟩
  let t : T := (u,y,⟨k,Nat.lt_succ_of_le hk⟩)
  exact ⟨t,m,congrArg (fun p : MvPolynomial V F => p.coeff m) (he t)⟩

end Q484.Mixed
