import Q484.SignedFull.DirectFinalJetMass
import Q484.SignedFull.DirectFinalJetField
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
variable {ι I J₀ C₀ F : Type} [Field F] [CharZero F] [DecidableEq (Col I J₀)] {n : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)

theorem jetNodeRename {U V : Type} (f : U → V) (hf : Function.Injective f)
    (p : MvPolynomial U F) : nodeMass σ 1 (rename f p) = nodeMass σ 1 p := by
  have hs : (rename f p).support = p.support.image (Finsupp.mapDomain f) := by
    ext m
    rw [mem_support_iff,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
      rw [coeff_rename_mapDomain _ hf] at h
      exact ⟨k,mem_support_iff.mpr h,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      rw [coeff_rename_mapDomain _ hf]
      exact mem_support_iff.mp hk
  simp only [nodeMass,hs,Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun k _ => by rw [coeff_rename_mapDomain _ hf]
  · exact (Finsupp.mapDomain_injective hf).injOn

private theorem jetBranchMass {V : Type} (a a' : V) (P Q : MvPolynomial V F)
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

theorem finalJetField_mass {H B : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ B)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (hc : ∀ i, ‖σ (c i)‖ ≤ B) (j : Fin n) (x : (ι × Fin 3) ⊕ FinalParam I J₀ C₀) :
    nodeMass σ 1 (finalJetField curve u₀ n₀ row col χ q₀ label e c j x) ≤ (6+B)*(2*(1+(n₀:ℝ)+H)) := by
  rcases x with ⟨i,b⟩ | x
  · have hv (a : Fin 2) :
        nodeMass σ 1 (rename (Sum.inr (α := ι × Fin 3))
          (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) a) (e j))) ≤
          2*(1+(n₀:ℝ)+H) := by
      rw [jetNodeRename σ _ Sum.inr_injective]
      exact finalJetMatrix_mass σ curve u₀ n₀ row col χ q₀ hH hχ hq _ _
    have ans := jetBranchMass (V := (ι × Fin 3) ⊕ FinalParam I J₀ C₀)
      (H := 2*(1+(n₀:ℝ)+H)) σ (.inl (i,0)) (.inl (i,1)) _ _ b (c i) hb (hc i) (hv 0) (hv 1)
    simp only [finalJetField]
    exact ans
  · simpa [finalJetField,nodeMass] using (show (0:ℝ) ≤ (6+B)*(2*(1+(n₀:ℝ)+H)) by positivity)

#print axioms finalJetField_mass
end Q484.Signed.Direct
