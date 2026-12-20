import Q484.HeightFull.ChosenGeneratorCosts
import Q484.Division.ReceivePadic
namespace Q484.HeightGrid
open Q484.Local Q484.Height Q484.Division NumberField IsDedekindDomain MvPolynomial
open scoped Classical NumberField

theorem chosenReciprocalCosts {I K : Type} [Fintype I] [Field K] [NumberField K]
    (q : ℕ) [Fact q.Prime] (X₀ : I → K) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let z := fun i => (algebraMap K F (X₀ i))⁻¹
      jointEnvelope (K:=F) (fun a => ∃ i, z i = a) Z ∧
      (∀ (σ : F →+* ℂ) i, ‖σ (z i)‖ ≤ Real.exp Z) ∧
      ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
        (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
        (v : ↥(primesOverFinset place (𝓞 F))) i,
          ‖algebraMap F (receiveField F q place v) (z i)‖ ≤ Real.exp Z := by
  obtain ⟨_,Z,hZ,h⟩ := fixedW_receive q
    (fun (_ : Fin 1) (i : I) => (C ((X₀ i)⁻¹) : MvPolynomial I K))
  refine ⟨Z,hZ,?_⟩
  intro F _ _ _ z
  obtain ⟨_,he,ha,hr⟩ := h F
  have eq (i : I) :
      (MvPolynomial.map (algebraMap K F) (C ((X₀ i)⁻¹) : MvPolynomial I K)).coeff 0 = z i := by
    simp [z]
  refine ⟨he.mono ?_ le_rfl,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨0,i,0,eq i⟩
  · intro σ i
    rw [← eq]
    exact ha σ 0 i 0
  · intro Base _ _ _ place _ _ v i
    let V := receiveField F q place v
    obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm ℚ_[q]
    letI : NontriviallyNormedField V :=
      { (inferInstance : NormedField V) with non_trivial := ⟨algebraMap ℚ_[q] V a, by
          rw [norm_algebraMap' V a]; exact ha⟩ }
    rw [← eq]
    exact hr (Cp:=V) (fun _ : Unit => algebraMap F V) () 0 i 0

#print axioms chosenReciprocalCosts
end Q484.HeightGrid
