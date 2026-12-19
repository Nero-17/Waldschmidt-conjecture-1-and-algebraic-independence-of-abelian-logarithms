import Q484.CrystalFull.JetHeightMany
namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {ι σ F : Type*} [Field F]

theorem jetMany_degree (w : σ → F) (P : MvPolynomial (JetManyCoordinates ι σ) F) :
    (aeval (jetManyVars w) P).totalDegree ≤ P.totalDegree := by
  classical
  have hv (i : JetManyCoordinates ι σ) : (jetManyVars w i).totalDegree ≤ 1 := by
    rcases i with i | b
    · simp [jetManyVars]
    cases b <;> simp [jetManyVars]
  conv_lhs => rw [P.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial (ι × Fin 3) F).totalDegree +
    (∏ i ∈ d.support, jetManyVars w i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ P.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem jetManyRename_degree (σ : Type*) (f : MvPolynomial (ι × Fin 3) F) :
    (rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) f).totalDegree = f.totalDegree := by
  have e : (aeval (jetManyVars (ι := ι) (fun _ : σ => (0:F)))).comp (rename Sum.inl) = AlgHom.id F _ := by
    ext i
    simp [jetManyVars]
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := jetMany_degree (fun _ : σ => (0:F)) (rename Sum.inl f)
  rw [show aeval (jetManyVars (fun _ : σ => (0:F))) (rename Sum.inl f) = f from DFunLike.congr_fun e f] at h
  exact h

theorem jetManyRename_integral (σ : Type*) (A : Subring F) (b : F) (f : MvPolynomial (ι × Fin 3) F)
    (hb : C b * f ∈ jetIntegral _ A) :
    C b * rename Sum.inl f ∈ jetIntegral (JetManyCoordinates ι σ) A := by
  intro m
  rw [coeff_C_mul]
  by_cases hm : (rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) f).coeff m = 0
  · rw [hm,mul_zero]
    exact A.zero_mem
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hm
  rw [coeff_rename_mapDomain _ Sum.inl_injective,← coeff_C_mul]
  exact hb a

theorem jetManyRename_mass (σ : Type*) (φ : F →+* ℂ) (f : MvPolynomial (ι × Fin 3) F) :
    simplexMass (MvPolynomial.map φ (rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) f)) =
    simplexMass (MvPolynomial.map φ f) := by
  classical
  let i := (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ)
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
      congrArg (fun x : JetManyCoordinates ι σ →₀ ℕ => x (i j)) hab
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

theorem jetMany_arch_bound (φ : F →+* ℂ) (w : σ → F) {L : ℝ} (hl : 1 ≤ L) (hw : ∀ s, ‖φ (w s)‖ ≤ L)
    (P : MvPolynomial (JetManyCoordinates ι σ) F) (N : ℕ) (hd : P.totalDegree ≤ N) :
    simplexMass (MvPolynomial.map φ (aeval (jetManyVars w) P)) ≤
      simplexMass (MvPolynomial.map φ P) * L ^ N := by
  classical
  have hz (i : JetManyCoordinates ι σ) :
      simplexMass (MvPolynomial.map φ (jetManyVars w i)) ≤ L := by
    rcases i with i | j
    · rw [jetManyVars,map_X]
      exact (simplexMass_X _).trans hl
    cases j
    · rw [jetManyVars,map_zero]
      simpa [simplexMass] using (zero_le_one.trans hl)
    · rw [jetManyVars,map_C]
      exact (simplexMass_C _).trans (hw _)
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  conv_rhs =>
    unfold simplexMass
    rw [support_map_of_injective P φ.injective,Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [aeval_monomial,coeff_map]
  change simplexMass (MvPolynomial.map φ
    (C (P.coeff m) * ∏ i ∈ m.support, jetManyVars w i ^ m i)) ≤ _
  rw [map_mul,map_C,map_prod]
  apply (simplexMass_mul _ _).trans
  refine mul_le_mul (simplexMass_C _) ?_ (simplexMass_nonneg _) (norm_nonneg _)
  refine (simplexMass_prod _ _).trans ?_
  calc
    _ ≤ ∏ i ∈ m.support, L ^ m i := by
      refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun i _ => ?_
      rw [map_pow]
      exact (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _) (hz i) _)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hl ((le_totalDegree hm).trans hd)

end Q484.CrystalFull
