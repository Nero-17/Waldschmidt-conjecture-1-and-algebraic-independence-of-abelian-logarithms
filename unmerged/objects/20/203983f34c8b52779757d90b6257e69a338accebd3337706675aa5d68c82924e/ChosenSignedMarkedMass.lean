import Q484.SignedFull.DirectFinalJetMarkedAffine
namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.HeightGrid Q484.Smooth MvPolynomial
variable {I J S F : Type} [Field F] [CharZero F]

theorem finalJetMarkedChi_mass (σ : F →ₐ[ℚ] ℂ) (s : I → F) (i : I) :
    nodeMass σ 1 (finalJetMarkedChi (J:=J) (S:=S) s i) ≤ 1 + ‖(σ (s i))⁻¹‖ := by
  rw [gridNodeSimplex,finalJetMarkedChi,map_add,map_X,map_C,map_inv₀]
  exact (simplexMass_add _ _).trans (add_le_add (simplexMass_X _) (simplexMass_C _))

theorem finalJetMarkedQ_mass (σ : F →ₐ[ℚ] ℂ) (i : I) :
    nodeMass σ 1 (finalJetMarkedQ (J:=J) (S:=S) F i) ≤ 1 := by
  rw [gridNodeSimplex,finalJetMarkedQ,map_X]
  exact simplexMass_X _

theorem finalJetMarked_mass (σ : F →ₐ[ℚ] ℂ) (s : I → F) {M : ℝ}
    (hs : ∀ i, ‖(σ (s i))⁻¹‖ ≤ M) :
    (∀ i, nodeMass σ 1 (finalJetMarkedChi (J:=J) (S:=S) s i) ≤ 1 + M) ∧
    (∀ i : I, nodeMass σ 1 (finalJetMarkedQ (J:=J) (S:=S) F i) ≤ 1 + M) :=
  ⟨fun i => (finalJetMarkedChi_mass σ s i).trans (add_le_add le_rfl (hs i)),
    fun i => (finalJetMarkedQ_mass σ i).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hs i)))⟩

#print axioms finalJetMarked_mass
end Q484.Signed.Direct
