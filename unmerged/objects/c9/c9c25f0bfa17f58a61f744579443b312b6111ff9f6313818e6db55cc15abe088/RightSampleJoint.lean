import Q484.SignedFull.RightJointAdd
namespace Q484.HeightGrid
open Q484.Local Q484.AddChange Q484.Upper MvPolynomial
variable {F V P Z Ξ X A : Type} [Field F] [NumberField F] [Fintype V] [Fintype X] [DecidableEq X]

theorem right_sample_joint (S : Finset P) (letters : P → Ξ → Matrix X X (MvPolynomial V F))
    (digits : Z → A → List Ξ) (T : Finset A) (w : Z → A → F) (c : Z → Matrix X X F)
    {p d : ℕ} (hdeg : ∀ v ∈ S, ∀ z i j, (letters v z i j).totalDegree ≤ d)
    (hlen : ∀ t a, a ∈ T → (digits t a).length ≤ p) {H G E : ℝ}
    (hop : jointEnvelope (fun z => ∃ v ∈ S, ∃ t i j e, (letters v t i j).coeff e = z) H)
    (hw : jointEnvelope (fun z => ∃ t a, a ∈ T ∧ w t a = z) G)
    (hc : jointEnvelope (fun z => ∃ t i j, c t i j = z) E) :
    let ops := fun v t => (∑ a ∈ T, (C (w t a) : MvPolynomial V F) •
      ((digits t a).map (letters v)).prod) + (c t).map (C : F →+* MvPolynomial V F)
    jointEnvelope (fun z => ∃ v ∈ S, ∃ t i j e, (ops v t i j).coeff e = z)
      (p * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d : ℝ)+1)^Fintype.card V))
       + G + Real.log ((T.card : ℝ)+1) + E + Real.log 2) := by
  intro ops
  classical
  let allOps := fun x : ↥S × Ξ => letters x.1.val x.2
  have h := polyJoint allOps p (fun x => hdeg x.1.val x.1.property x.2)
    (hop.mono (by rintro _ ⟨⟨v,t⟩,i,j,e,rfl⟩; exact ⟨v.val,v.property,t,i,j,e,rfl⟩) le_rfl)
  refine (joint_add_zero (jointEnvelope_linear (X := A) h hw T.card) hc).mono ?_ le_rfl
  rintro _ ⟨v,hv,t,i,j,e,rfl⟩
  simp only [ops,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,MvPolynomial.coeff_add,MvPolynomial.coeff_sum,coeff_C_mul]
  refine ⟨_,_,?_,?_,rfl⟩
  · refine ⟨T,fun a => (((digits t a).map (letters v)).prod i j).coeff e,w t,
      le_rfl,?_,fun a ha => ⟨t,a,ha,rfl⟩,Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
    intro a ha
    refine ⟨(digits t a).map (Prod.mk (⟨v,hv⟩ : ↥S)),by simpa using hlen t a ha,i,j,e,?_⟩
    simp only [List.map_map, Function.comp_def, allOps]
  · by_cases he : e = 0
    · subst e
      exact Or.inl ⟨t,i,j,by simp⟩
    · right
      simp [MvPolynomial.coeff_C,he,Ne.symm he]
end Q484.HeightGrid

