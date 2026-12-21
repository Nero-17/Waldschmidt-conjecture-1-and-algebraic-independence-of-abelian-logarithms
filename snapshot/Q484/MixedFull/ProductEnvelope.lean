import Q484.AddChange.Multiply
import Q484.AddChange.LetterSum
import Q484.Local.EnvelopeIdeal

namespace Q484.Mixed
open MvPolynomial Q484.Local Q484.Smooth Q484.AddChange Q484.Tensor
open scoped NumberField Classical

variable {I T F X Y : Type} [Field F]

private theorem renamed_zero_off {S : Type} (f : I → S) (P : MvPolynomial I F)
    (a : S →₀ ℕ) (ha : (rename f P).coeff a ≠ 0) (s : S) (hs : ∀ i, f i ≠ s) :
    a s = 0 := by
  obtain ⟨b,rfl,hb⟩ := coeff_rename_ne_zero f P a ha
  clear ha hb
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b h k => simp [Finsupp.mapDomain_add, h, k]
  | single i n => simp [Finsupp.mapDomain_single, hs i]

theorem independentProductCoefficient (P : MvPolynomial I F) (Q : MvPolynomial T F)
    (d : (I ⊕ T) →₀ ℕ) :
    let z := (rename Sum.inl P * rename Sum.inr Q : MvPolynomial (I ⊕ T) F).coeff d
    z = 0 ∨ ∃ a b, P.coeff a * Q.coeff b = z := by
  classical
  let p : MvPolynomial (I ⊕ T) F := rename Sum.inl P
  let q : MvPolynomial (I ⊕ T) F := rename Sum.inr Q
  let l := d.filter (fun i => i.isLeft)
  let r := d.filter (fun i => i.isRight)
  have hd : l + r = d := by
    ext i
    cases i <;> simp [l,r,Finsupp.filter_apply]
  have h : (p * q).coeff d = p.coeff l * q.coeff r := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (l,r) (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd) ?_
    rintro ⟨a,b⟩ hab hne
    by_cases ha : p.coeff a = 0
    · simp [ha]
    by_cases hb : q.coeff b = 0
    · simp [hb]
    exfalso
    apply hne
    have he : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hl : a = l := by
      unfold l
      rw [← he]
      ext i
      cases i with
      | inl i =>
        have hz := renamed_zero_off (Sum.inr : T → I ⊕ T) Q b hb (.inl i) (by simp)
        simp [Finsupp.filter_apply, hz]
      | inr i =>
        have hz := renamed_zero_off (Sum.inl : I → I ⊕ T) P a ha (.inr i) (by simp)
        simp [hz]
    exact Prod.ext hl (add_left_cancel (show l + b = l + r by rw [hl] at he; exact he.trans hd.symm))
  change (p * q).coeff d = 0 ∨ ∃ a b, P.coeff a * Q.coeff b = (p * q).coeff d
  rw [h]
  by_cases ha : p.coeff l = 0
  · exact Or.inl (by rw [ha,zero_mul])
  by_cases hb : q.coeff r = 0
  · exact Or.inl (by rw [hb,mul_zero])
  obtain ⟨a,ea,_⟩ := coeff_rename_ne_zero (Sum.inl : I → I ⊕ T) P l ha
  obtain ⟨b,eb,_⟩ := coeff_rename_ne_zero (Sum.inr : T → I ⊕ T) Q r hb
  refine Or.inr ⟨a,b,?_⟩
  unfold p q
  rw [← ea, ← eb, coeff_rename_mapDomain _ Sum.inl_injective,
    coeff_rename_mapDomain _ Sum.inr_injective]

variable [NumberField F] (P : X → MvPolynomial I F) (Q : Y → MvPolynomial T F)
    {H G : ℝ}
    (hP : jointEnvelope (fun z => ∃ x d, (P x).coeff d = z) H)
    (hQ : jointEnvelope (fun z => ∃ y d, (Q y).coeff d = z) G)

include hP hQ in
theorem independentProductEnvelope :
    jointEnvelope (fun z => ∃ x y d, (rename Sum.inl (P x) * rename Sum.inr (Q y) :
      MvPolynomial (I ⊕ T) F).coeff d = z) (H + G) := by
  refine (jointEnvelope_multiply hP hQ 1).mono ?_ (by simp)
  rintro _ ⟨x,y,d,rfl⟩
  rcases independentProductCoefficient (P x) (Q y) d with h | ⟨a,b,h⟩
  · exact Or.inl h
  exact Or.inr ⟨_,_,1,⟨x,a,rfl⟩,⟨y,b,rfl⟩,le_rfl,by simpa using h⟩

include hP hQ in
theorem independentProductIdeal :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H + G ∧
      ∀ x y d, IdealClears D ((rename Sum.inl (P x) * rename Sum.inr (Q y) :
        MvPolynomial (I ⊕ T) F).coeff d) := by
  obtain ⟨D,hD,hB,hc⟩ := (independentProductEnvelope P Q hP hQ).ideal
  exact ⟨D,hD,hB,fun x y d => hc _ ⟨x,y,d,rfl⟩⟩

end Q484.Mixed
