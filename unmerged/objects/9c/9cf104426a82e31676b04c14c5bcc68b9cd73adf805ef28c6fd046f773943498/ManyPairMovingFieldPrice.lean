import Q484.JointCrystal.ManyPairMovingLong
import Q484.JointCrystal.ManyPairSymbolicFixed
import Q484.JointCrystal.ManyPairJetUniform

namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.Smooth Q484.Readout
open Q484.CrystalFull Q484.Local NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
variable {S K : Type} [Fintype S] [DecidableEq S] {d : ℕ}
  (h : Fin d ≃ Letter S) [Field K] [NumberField K]
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)

theorem manyPairMovingAxes (g₂ : Option S × Fin 2 → K) (l : Fin d) :
    frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h K l) =
      manyPairAxes h g₂ l := by
  unfold manyPairAxes manyPairUnit
  simp only [Equiv.symm_apply_eq]

theorem manyPairMovingFieldPrice (g₂ : Option S × Fin 2 → K) :
    let W := fun l => frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∃ (e a : ℕ) (G : ℝ), 0 < a ∧ 0 ≤ G ∧ (∀ l j, (W l j).totalDegree ≤ e) ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let B := Ideal.span {(a : 𝓞 F)}
      B ≠ ⊥ ∧ normalizedLogNorm B ≤ Real.log a ∧
      (∀ l j m, IdealClears B (algebraMap K F ((W l j).coeff m))) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) l j,
        (MvPolynomial.map (algebraMap K F) (W l j)).totalDegree ≤ e ∧
        nodeMass σ 1 (MvPolynomial.map (algebraMap K F) (W l j)) ≤ G := by
  intro W
  let Z := fun i : Fin d × (Unit × P Lab) => W i.1 i.2
  obtain ⟨e,G,hG,he,hσ⟩ := manyPairFixedPolynomial Z
  obtain ⟨a,ha,hw⟩ := jetField_clear (fun j : Σ i, ↥(Z i).support => (Z j.1).coeff j.2.val)
  refine ⟨e,a,G,ha,hG,fun l j => he (l,j),?_⟩
  intro F _ _ _ B
  refine ⟨natCast_span_ne_bot ha,?_,?_,fun σ l j => hσ F σ (l,j)⟩
  · unfold B
    rw [normalizedLogNorm_natCast]
  · intro l j m
    apply idealClears_natCast
    have hc : IsIntegral ℤ ((a : K) * (Z (l,j)).coeff m) := by
      by_cases hm : m ∈ (Z (l,j)).support
      · exact hw ⟨(l,j),⟨m,hm⟩⟩
      · rw [notMem_support_iff.mp hm,mul_zero]
        exact isIntegral_zero
    have hf : IsIntegral ℤ (algebraMap K F ((a:K)*(Z (l,j)).coeff m)) :=
      IsIntegral.map (algebraMap K F).toIntAlgHom hc
    rw [map_mul,map_natCast] at hf
    exact hf

theorem manyPairMovingFieldPriceFinite (A : Option S → Polynomial K) (T : Finset K) :
    let W := fun (t : ↥T) l => frameManyW (fun i => (A i.1).eval t.val) (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∃ (e a : ℕ) (G : ℝ), 0 < a ∧ 0 ≤ G ∧ (∀ t l j, (W t l j).totalDegree ≤ e) ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let B := Ideal.span {(a : 𝓞 F)}
      B ≠ ⊥ ∧ normalizedLogNorm B ≤ Real.log a ∧
      (∀ t l j m, IdealClears B (algebraMap K F ((W t l j).coeff m))) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) t l j,
        (MvPolynomial.map (algebraMap K F) (W t l j)).totalDegree ≤ e ∧
        nodeMass σ 1 (MvPolynomial.map (algebraMap K F) (W t l j)) ≤ G := by
  intro W
  let Z := fun i : ↥T × Fin d × (Unit × P Lab) => W i.1 i.2.1 i.2.2
  obtain ⟨e,G,hG,he,hσ⟩ := manyPairFixedPolynomial Z
  obtain ⟨a,ha,hw⟩ := jetField_clear (fun j : Σ i, ↥(Z i).support => (Z j.1).coeff j.2.val)
  refine ⟨e,a,G,ha,hG,fun t l j => he (t,l,j),?_⟩
  intro F _ _ _ B
  refine ⟨natCast_span_ne_bot ha,?_,?_,fun σ t l j => hσ F σ (t,l,j)⟩
  · unfold B
    rw [normalizedLogNorm_natCast]
  · intro t l j m
    apply idealClears_natCast
    have hc : IsIntegral ℤ ((a : K) * (Z (t,l,j)).coeff m) := by
      by_cases hm : m ∈ (Z (t,l,j)).support
      · exact hw ⟨(t,l,j),⟨m,hm⟩⟩
      · rw [notMem_support_iff.mp hm,mul_zero]
        exact isIntegral_zero
    have hf : IsIntegral ℤ (algebraMap K F ((a:K)*(Z (t,l,j)).coeff m)) :=
      IsIntegral.map (algebraMap K F).toIntAlgHom hc
    rw [map_mul,map_natCast] at hf
    exact hf

#print axioms manyPairMovingFieldPriceFinite
#print axioms manyPairMovingAxes
#print axioms manyPairMovingFieldPrice
end Q484.JointCrystal
