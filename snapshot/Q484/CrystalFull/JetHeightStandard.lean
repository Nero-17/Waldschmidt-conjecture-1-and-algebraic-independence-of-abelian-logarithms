import Q484.CrystalFull.JetHeightNumberField
import Q484.CrystalFull.JetStandardBase

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {ι σ F K : Type*} [Field F] [CharZero F] [Fintype ι]

noncomputable def jetStandardField (ι : Type*) [Fintype ι] (A B : Polynomial F) :
    Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F) :=
  polynomialField (horizontalField (baseAlpha A B) (baseBeta A B)
    (basePolynomial A * C (2:F)⁻¹)
    (4 * ((basePolynomial A * C (2:F)⁻¹) * baseBeta A B * C (6:F)⁻¹))
    (baseReciprocal (A^3-27*B^2)))

theorem jetStandardBase_field (σ ι : Type*) [Fintype ι] [NormedField K] [CharZero K]
    (φ : F →+* K) (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0) :
    (jetStandardBase (σ := σ) φ A B h).field (ι := ι) = jetStandardField ι A B := rfl

noncomputable def jetStandardTransport (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :=
  centralTransport (A^3-27*B^2) (jetStandardField ι A B) (rename Sum.inl f) u H

theorem jetStandardTransport_eq (σ : Type*) [NormedField K] [CharZero K]
    (φ : F →+* K) (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    centralTransport (A^3-27*B^2) (jetStandardBase (σ := σ) φ A B h).field
      (rename Sum.inl f) u H = jetStandardTransport A B f u H := rfl

omit [Fintype ι] [CharZero F] in
theorem jetRename_degree (f : MvPolynomial (ι × Fin 3) F) :
    (rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f).totalDegree = f.totalDegree := by
  have e : (jetSpecialize (ι := ι) (0:F)).comp (rename Sum.inl) = AlgHom.id F _ := by
    ext i
    simp [jetSpecialize,jetSpecializeVars]
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := jetSpecialize_degree (0:F) (rename Sum.inl f)
  rw [show jetSpecialize (0:F) (rename Sum.inl f) = f from DFunLike.congr_fun e f] at h
  exact h

omit [Fintype ι] [CharZero F] in
theorem jetRename_integral (A : Subring F) (b : F) (f : MvPolynomial (ι × Fin 3) F)
    (hb : C b * f ∈ jetIntegral _ A) :
    C b * rename Sum.inl f ∈ jetIntegral (HorizontalCoordinates ι) A := by
  intro m
  rw [coeff_C_mul]
  by_cases hm : (rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f).coeff m = 0
  · rw [hm,mul_zero]
    exact A.zero_mem
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hm
  rw [coeff_rename_mapDomain _ Sum.inl_injective,← coeff_C_mul]
  exact hb a

omit [Fintype ι] [CharZero F] in
theorem jetRename_mass (φ : F →+* ℂ) (f : MvPolynomial (ι × Fin 3) F) :
    simplexMass (MvPolynomial.map φ (rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f)) =
    simplexMass (MvPolynomial.map φ f) := by
  classical
  let i := (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι)
  unfold simplexMass
  rw [support_map_of_injective _ φ.injective,support_map_of_injective _ φ.injective]
  symm
  refine Finset.sum_bij (fun a _ => a.mapDomain i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_support_iff,coeff_rename_mapDomain _ Sum.inl_injective]
    exact mem_support_iff.mp ha
  · intro a _ b _ hab
    ext j
    have e : (a.mapDomain i) (i j) = (b.mapDomain i) (i j) :=
      congrArg (fun x : HorizontalCoordinates ι →₀ ℕ => x (i j)) hab
    have he (d : (ι × Fin 3) →₀ ℕ) : (d.mapDomain i) (i j) = d j := by
      induction d using Finsupp.induction with
      | zero => simp
      | single_add l n d _ _ ih =>
        rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.add_apply,
          Finsupp.add_apply,ih]
        simp [Finsupp.single_apply,i]
    rwa [he,he] at e
  · intro m hm
    obtain ⟨a,rfl,ha⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hm)
    exact ⟨a,mem_support_iff.mpr ha,rfl⟩
  · intro a _
    rw [coeff_map,coeff_map,coeff_rename_mapDomain _ Sum.inl_injective]

end Q484.CrystalFull
