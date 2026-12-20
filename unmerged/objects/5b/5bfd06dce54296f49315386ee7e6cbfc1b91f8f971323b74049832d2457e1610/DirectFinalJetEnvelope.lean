import Q484.SignedFull.DirectFinalJetField
import Q484.SignedFull.DirectFinalJetMass
import Q484.Local.LiftEnvelope

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Local Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F : Type} [Field F] [NumberField F] [DecidableEq (Col I J₀)] {n : ℕ}
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)

private theorem jetFieldCoeff {V : Type} (a : V) (P Q : MvPolynomial V F)
    (b : Fin 3) (z : F) {D : Ideal (𝓞 F)} (hz : IdealClears D z)
    (hp : gridIdealClear ⊤ P) (hq : gridIdealClear ⊤ Q)
    (σ : F →ₐ[ℚ] ℂ) {H B : ℝ} (hb : 0 ≤ B) (hs : ‖σ z‖ ≤ B)
    (hP : ∀ m, ‖σ (P.coeff m)‖ ≤ H) (hQ : ∀ m, ‖σ (Q.coeff m)‖ ≤ H)
    (a' : V) (m : V →₀ ℕ) :
    let R := if b = 0 then X a' * P else if b = 1 then (C (6:F)*X a^2-C z)*P else X a*P+Q
    IdealClears D (R.coeff m) ∧ ‖σ (R.coeff m)‖ ≤ (6+B)*H := by
  have hH := (norm_nonneg _).trans (hP 0)
  have hX (x : V) (R : MvPolynomial V F) (hr : gridIdealClear ⊤ R)
      (h : ∀ i, ‖σ (R.coeff i)‖ ≤ H) :
      gridIdealClear ⊤ (X x * R) ∧ ∀ i, ‖σ ((X x * R).coeff i)‖ ≤ H := by
    constructor
    · intro i
      rw [coeff_X_mul']
      split
      · exact hr _
      · exact fun _ _ => ⟨0,by simp⟩
    · intro i
      rw [coeff_X_mul']
      split
      · exact h _
      · simpa using hH
  obtain ⟨h₁,h₂⟩ := hX a P hp hP
  intro R
  unfold R
  split
  · obtain ⟨h₃,h₄⟩ := hX a' P hp hP
    exact ⟨(h₃ m).restrict le_top,(h₄ m).trans (le_mul_of_one_le_left hH (by linarith))⟩
  split
  · obtain ⟨h₃,h₄⟩ := hX a _ h₁ h₂
    rw [sub_mul,pow_two,mul_assoc,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul]
    constructor
    · have h6 : IdealClears D (6:F) := fun d _ => ⟨d*6,by rw [map_mul,map_ofNat]⟩
      have ha : IdealClears D ((6:F)*(X a*(X a*P)).coeff m) := by simpa using h6.mul (h₃ m)
      have hc : IdealClears D (z*P.coeff m) := by simpa using hz.mul (hp m)
      intro d hd
      obtain ⟨x,hx⟩ := ha d hd
      obtain ⟨y,hy⟩ := hc d hd
      exact ⟨x-y,by rw [mul_sub,hx,hy,map_sub]⟩
    · rw [map_sub,map_mul,map_mul,map_ofNat,add_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (by norm_num) (h₄ _) (norm_nonneg _) (by norm_num))
        (mul_le_mul hs (hP _) (norm_nonneg _) hb)
  · have hadd (p q : MvPolynomial V F) : (p+q).coeff m = p.coeff m + q.coeff m := rfl
    rw [hadd,map_add]
    exact ⟨((h₁ m).add (hq m)).restrict le_top,(norm_add_le _ _).trans
      ((add_le_add (h₂ m) (hQ m)).trans (by nlinarith))⟩

private theorem renameFieldBound {U V : Type} (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial U F)
    {B : ℝ} (hp : gridIdealClear ⊤ p) (hb : nodeMass σ 1 p ≤ B) (m : V ⊕ U →₀ ℕ) :
    IdealClears (⊤ : Ideal (𝓞 F)) ((rename Sum.inr p).coeff m) ∧
    ‖σ ((rename Sum.inr p).coeff m)‖ ≤ B := by
  by_cases hz : (rename Sum.inr p).coeff m = 0
  · rw [hz,map_zero,norm_zero]
    exact ⟨fun _ _ => ⟨0,by simp⟩,(nodeMass_pos₀ _ _ _).trans hb⟩
  obtain ⟨l,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hz
  rw [coeff_rename_mapDomain _ Sum.inr_injective]
  refine ⟨hp l,?_⟩
  rw [gridNodeSimplex] at hb
  have hr := (simplexMass_partial (MvPolynomial.map σ.toRingHom p) {l}).trans hb
  rw [Finset.sum_singleton,coeff_map] at hr
  change ‖σ.toRingHom (p.coeff l)‖ ≤ B
  exact hr

theorem finalJetField_envelope {H B : ℝ} {d : ℕ} (hd : d ≠ 0) (hH : 0 ≤ H) (hb : 0 ≤ B)
    (hχ : ∀ i, gridIdealClear ⊤ (χ i)) (hq : ∀ i, gridIdealClear ⊤ (q₀ i))
    (hχ' : ∀ (σ : F →ₐ[ℚ] ℂ) i, nodeMass σ 1 (χ i) ≤ H)
    (hq' : ∀ (σ : F →ₐ[ℚ] ℂ) i, nodeMass σ 1 (q₀ i) ≤ H)
    (hc : ∀ i, IdealClears (Ideal.span {(d : 𝓞 F)}) (c i))
    (hc' : ∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (c i)‖ ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ j x m, (finalJetField curve u₀ n₀ row col χ q₀ label e c j x).coeff m = z)
      (Real.log d + Real.log (max 1 ((6+B)*(2*(1+(n₀:ℝ)+H))))) := by
  have bound (σ : F →ₐ[ℚ] ℂ) (j : Fin n) (x : (ι × Fin 3) ⊕ FinalParam I J₀ C₀) (m) :
      let v := (finalJetField curve u₀ n₀ row col χ q₀ label e c j x).coeff m
      IdealClears (Ideal.span {(d : 𝓞 F)}) v ∧ ‖σ v‖ ≤ (6+B)*(2*(1+(n₀:ℝ)+H)) := by
    rcases x with ⟨i,b⟩ | x
    · let P := fun a => finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) a) (e j)
      let V := fun a => rename (Sum.inr (α := ι × Fin 3)) (P a)
      have hv (a : Fin 2) (k) : IdealClears (⊤ : Ideal (𝓞 F)) ((V a).coeff k) ∧
          ‖σ ((V a).coeff k)‖ ≤ 2*(1+(n₀:ℝ)+H) := by
        exact renameFieldBound σ (P a)
          (finalJetMatrix_integral curve u₀ n₀ row col χ q₀ hχ hq (finalEllipticRow (label i) a) (e j))
          (finalJetMatrix_mass σ curve u₀ n₀ row col χ q₀ hH (hχ' σ) (hq' σ) (finalEllipticRow (label i) a) (e j)) k
      have ans := jetFieldCoeff (H := 2*(1+(n₀:ℝ)+H)) (V := (ι × Fin 3) ⊕ FinalParam I J₀ C₀) (.inl (i,0)) (V 0) (V 1) b (c i) (hc i)
        (fun k => (hv 0 k).1) (fun k => (hv 1 k).1) σ hb (hc' σ i)
        (fun k => (hv 0 k).2) (fun k => (hv 1 k).2) (.inl (i,1)) m
      exact ans
    · change IdealClears (Ideal.span {(d : 𝓞 F)}) (0:F) ∧ ‖σ (0:F)‖ ≤ (6+B)*(2*(1+(n₀:ℝ)+H))
      rw [map_zero,norm_zero]
      exact ⟨fun _ _ => ⟨0,by simp⟩,by positivity⟩
  refine principal_joint_envelope _ d hd ((6+B)*(2*(1+(n₀:ℝ)+H))) ?_ ?_
  · rintro _ ⟨j,x,m,rfl⟩
    exact (bound ((Classical.arbitrary (InfinitePlace F)).embedding.toRatAlgHom) j x m).1
  · rintro _ ⟨j,x,m,rfl⟩ σ
    exact (bound σ.toRatAlgHom j x m).2

#print axioms finalJetField_envelope

end Q484.Signed.Direct
