import Q484.MixedFull.MarkedTorusPolynomial
import Q484.MixedFull.ProductJetEnvelope
import Q484.Mixed.CharacterEnvelope

namespace Q484.Mixed
open MvPolynomial Q484.Local Q484.PositiveSection Q484.HeightGrid Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {F I T Ω G : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}

theorem markedTorusLinear_layer (a : T → ℤ) (k : ℕ) :
    markedTorusLinear I F a ^ k * C ((k.factorial : F)⁻¹) =
      characterLayer I 1 1 (1 : T → Fˣ) a k := by
  simp [markedTorusLinear,characterLayer,expLayer,Fintype.sum_sum_type]

private theorem cut_as_sum (f : ℕ → MvPolynomial I F) (cut n : ℕ) :
    (∑ i : Fin (cut+1), if i.val ≤ cut-n then f i.val else 0) = jetCut f (cut-n) := by
  have h : (Finset.range (cut+1)).filter (fun i => i ≤ cut-n) =
      Finset.range (cut-n+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [jetCut, ← h, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]

theorem markedTorusPolynomialEnvelope [NumberField F]
    (J cut N : ℕ) (A : ℝ) (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ)
    (t : Fin d) (hN : 0 < N) (hrow : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F) ^ N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (markedTorusPolynomial I (row y) N (ζ y) (χ u) t k cut).coeff m = z)
      ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 A)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T))) := by
  let X := Ω × G × Fin (J+1)
  let P := fun (x : X) (j : Fin (cut+1)) => if j.val ≤ cut-x.2.2.val then
    characterLayer I (row x.2.1) N (ζ x.2.1) (χ x.1) j.val else 0
  let Q := fun (x : X) (_ : Fin (cut+1)) =>
    characterLayer I 1 1 (1 : T → Fˣ) (χ x.1) x.2.2.val
  have hp : ∀ x j, (P x j).totalDegree ≤ cut := by
    intro x j
    unfold P
    split
    · exact (characterLayer_degree _ _ _ _ _).trans (Nat.le_of_lt_succ j.isLt)
    · simp
  have hq : ∀ x j, (Q x j).totalDegree ≤ J :=
    fun x _ => (characterLayer_degree _ _ _ _ _).trans (Nat.le_of_lt_succ x.2.2.isLt)
  have hP : jointEnvelope (K := F) (fun z => ∃ x j m, (P x j).coeff m = z)
      (Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) := by
    apply jointWithZero (characterEnvelope (F := F) I T cut N hN A)
    rintro _ ⟨x,j,m,rfl⟩
    unfold P
    split
    · exact Or.inr ⟨_,_,hrow x.2.1,Nat.le_of_lt_succ j.isLt,_,_,hζ x.2.1,hχ x.1,m,rfl⟩
    · simp
  have hQ : jointEnvelope (K := F) (fun z => ∃ x j m, (Q x j).coeff m = z)
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 A)) := by
    refine (characterEnvelope (F := F) I T J 1 (by decide) A).mono ?_ (by simp)
    rintro _ ⟨x,j,m,rfl⟩
    exact ⟨1,_,le_rfl,Nat.le_of_lt_succ x.2.2.isLt,1,_,by simp,hχ x.1,m,rfl⟩
  apply jointWithZero (zeroJetJointConvolution P Q cut J _ _ hp hq hP hQ).2
  rintro _ ⟨u,y,k,hk,m,rfl⟩
  unfold markedTorusPolynomial
  split
  · have ht : k t ≤ J := (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)).trans hk
    refine Or.inr ⟨(u,y,⟨k t,Nat.lt_succ_of_le ht⟩),m,?_⟩
    simp only [P,Q,← Finset.sum_mul, markedTorusLinear_layer]
    rw [cut_as_sum (characterLayer I (row y) N (ζ y) (χ u)) cut (k t)]
  · simp

end Q484.Mixed
