import Q484.SignedFull.DirectPsiRawManyField
import Q484.SignedFull.DirectPsiRawFieldCost
import Q484.SignedFull.DirectPsiRawFieldRecv
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial NumberField
open scoped Classical NumberField
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : PsiAxis I → F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 2500000

theorem rawPsiManyField_eq (i : Fin d) (j : PsiGenerator I J) :
    ∃ a, rawPsiManyField n g₂ t row col e i j = rawPsiField n (g₂ a) t row col e i j := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · exact ⟨.inr (.inl 0),rfl⟩
  · exact ⟨a,rfl⟩
  · exact ⟨.inr (.inl 0),rfl⟩
  · exact ⟨.inr (.inl 0),rfl⟩
variable [NumberField F]
theorem rawPsiManyField_deg (i : Fin d) (j : PsiGenerator I J) :
    (rawPsiManyField n g₂ t row col e i j).totalDegree ≤ 3 := by
  obtain ⟨a,h⟩ := rawPsiManyField_eq n g₂ t row col e i j
  rw [h]
  exact rawPsiField_deg n _ t row col e i j

theorem rawPsiManyField_clear {D : Ideal (𝓞 F)}
    (h2 : IdealClears D (2:F)⁻¹) (hg : ∀ a, IdealClears D (g₂ a/2))
    (ht : ∀ i, IdealClears D (t i)) (i : Fin d) (j : PsiGenerator I J) :
    gridIdealClear (D^2) (rawPsiManyField n g₂ t row col e i j) := by
  obtain ⟨a,h⟩ := rawPsiManyField_eq n g₂ t row col e i j
  rw [h]
  exact rawPsiField_clear n _ t row col e h2 (hg a) ht i j

theorem rawPsiManyField_mass (φ : F →+* ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hg : ∀ a, ‖φ (g₂ a/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) :
    simplexMass (MvPolynomial.map φ (rawPsiManyField n g₂ t row col e i j)) ≤
      (8+H+H^2)*((n:ℝ)+1) := by
  obtain ⟨a,h⟩ := rawPsiManyField_eq n g₂ t row col e i j
  rw [h]
  exact rawPsiField_mass n _ t row col e φ hH (hg a) ht i j

theorem rawPsiManyField_recv {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : F →+* K) {H : ℝ} (hH : 1 ≤ H) (h2 : ‖φ (2:F)⁻¹‖ ≤ H)
    (hg : ∀ a, ‖φ (g₂ a/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) (m : PsiGenerator I J →₀ ℕ) :
    ‖φ ((rawPsiManyField n g₂ t row col e i j).coeff m)‖ ≤ 8+H+H^2 := by
  obtain ⟨a,h⟩ := rawPsiManyField_eq n g₂ t row col e i j
  rw [h]
  exact rawPsiField_recv n _ t row col e φ hH h2 (hg a) ht i j m

#print axioms rawPsiManyField_deg
#print axioms rawPsiManyField_clear
#print axioms rawPsiManyField_mass
#print axioms rawPsiManyField_recv
end
end Q484.Signed.Direct
