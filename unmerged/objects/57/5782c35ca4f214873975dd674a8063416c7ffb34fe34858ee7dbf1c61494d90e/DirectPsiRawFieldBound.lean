import Q484.SignedFull.DirectPsiRawPhysical
import Q484.Readout.FlowMass
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 3500000
theorem rawPsiField_bound (i : Fin d) (B : MvPolynomial (PsiGenerator I J) F → ℝ → Prop)
    (mono : ∀ {p a b}, B p a → a ≤ b → B p b)
    (mul : ∀ {p q a b}, B p a → B q b → B (p*q) (a*b))
    (add : ∀ {p q a b}, B p a → B q b → B (p+q) (a+b))
    (neg : ∀ {p a}, B p a → B (-p) a)
    (atom : ∀ j, B (X j) 1)
    {H N : ℝ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (h6 : B (C 6) 6) (h2 : B (C (2:F)⁻¹) H) (hg : B (C (g₂/2)) H)
    (ht : ∀ i, B (C (t i)) H)
    (vel : ∀ l, B (C (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) l)) N)
    (j : PsiGenerator I J) :
    B (rawPsiField n g₂ t row col e i j) ((8+H+H^2)*N) := by
  have h0 : 0 ≤ N := by linarith
  have hb : 1 ≤ 8+H+H^2 := by nlinarith
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · exact mono (vel _) (le_mul_of_one_le_left h0 hb)
  · fin_cases r
    · refine mono (add (mul (atom _) (vel _)) (vel _)) ?_
      rw [one_mul,← two_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) h0
    · exact mono (mul (atom _) (vel _)) (mul_le_mul_of_nonneg_right hb h0)
    · simp only [rawPsiField,sub_eq_add_neg,sq]
      refine mono (mul (add (mul h6 (mul (atom _) (atom _))) (neg hg)) (vel _)) ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith) h0
  · have h (a b : Col I J) (l m : PsiGenerator I J) :=
      add (vel a) (mul (mul (mul (add (atom l) (neg (ht (col j)))) (atom m)) h2) (vel b))
    have he : 1*(N+(1+H)*1*H*N) ≤ (8+H+H^2)*N := by
      rw [one_mul,← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) h0
    cases s <;> simp only [rawPsiField,sub_eq_add_neg,Bool.false_eq_true,if_false,if_true]
    · exact mono (mul (atom _) (neg (h _ _ _ _))) he
    · exact mono (mul (atom _) (h _ _ _ _)) he
  · simp only [rawPsiField,sq]
    exact mono (mul (mul (neg (mul (atom _) (atom _))) (atom _)) (vel _))
      (mul_le_mul_of_nonneg_right (by simpa [sq] using hb) h0)

theorem rawPsiField_mass (φ : F →+* ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hg : ‖φ (g₂/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) :
    simplexMass (MvPolynomial.map φ (rawPsiField n g₂ t row col e i j)) ≤
      (8+H+H^2)*((n:ℝ)+1) := by
  let B := fun (p : MvPolynomial (PsiGenerator I J) F) (a : ℝ) =>
    simplexMass (MvPolynomial.map φ p) ≤ a
  have ct {x : F} {a : ℝ} (h : ‖φ x‖ ≤ a) : B (C x) a := by
    unfold B
    rw [map_C]
    exact (simplexMass_C _).trans h
  refine rawPsiField_bound n g₂ t row col e i B (fun hp hab => le_trans hp hab) ?_ ?_ ?_
    ?_ hH (by simp) (ct (by rw [map_ofNat]; norm_num)) (ct (by rw [map_inv₀,map_ofNat]; norm_num; linarith)) (ct hg) (fun l => ct (ht l)) ?_ j
  · intro p q a b hp hq
    unfold B at *
    rw [map_mul]
    exact (simplexMass_mul _ _).trans (mul_le_mul hp hq (simplexMass_nonneg _)
      ((simplexMass_nonneg _).trans hp))
  · intro p q a b hp hq
    unfold B at *
    rw [map_add]
    exact (simplexMass_add _ _).trans (add_le_add hp hq)
  · intro p a hp
    unfold B at *
    rw [map_neg]
    simpa [simplexMass] using hp
  · intro l
    unfold B
    rw [map_X]
    exact simplexMass_X _
  · intro l
    apply ct
    cases l <;> simp [chosenPhysicalTangent,Pi.single_apply] <;> split <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) n]
#print axioms rawPsiField_mass
end
end Q484.Signed.Direct
