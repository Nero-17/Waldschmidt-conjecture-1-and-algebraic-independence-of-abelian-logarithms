import Q484.MixedSlots.ThreeGridZeroRawTransferN7
import Q484.Katz.Entry77RecombineMass
namespace Q484.MixedSlots
open Q484.Smooth Q484.Arch Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 2600000

theorem threeGridPackMassN7 {V I L : Type} [Field L] (φ : L →+* ℂ)
    (p : MvPolynomial (V ⊕ I) L) (m : V →₀ ℕ) :
    simplexMass (MvPolynomial.map φ ((threeGridPack p).coeff m)) ≤
      simplexMass (MvPolynomial.map φ p) := by
  have pack (d : (V ⊕ I) →₀ ℕ) (a : L) :
      ∃ u v, threeGridPack (monomial d a) = monomial u (monomial v a) := by
    induction d using Finsupp.induction with
    | zero => exact ⟨0,0,by change threeGridPack (C a) = C (C a); simp [threeGridPack]⟩
    | single_add j n d _ _ ih =>
      obtain ⟨u,v,h⟩ := ih
      rw [monomial_single_add,map_mul,map_pow,h]
      cases j with
      | inl j =>
        refine ⟨Finsupp.single j n + u,v,?_⟩
        rw [show threeGridPack (X (.inl j) : MvPolynomial (V ⊕ I) L) = X j by simp [threeGridPack],
          X_pow_eq_monomial,monomial_mul,one_mul]
      | inr j =>
        refine ⟨u,Finsupp.single j n + v,?_⟩
        rw [show threeGridPack (X (.inr j) : MvPolynomial (V ⊕ I) L) = C (X j) by simp [threeGridPack],
          ← map_pow, X_pow_eq_monomial, C_mul_monomial, monomial_mul, one_mul]
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum,map_sum]
  conv_rhs =>
    unfold simplexMass
    rw [support_map_of_injective _ φ.injective]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  obtain ⟨u,v,h⟩ := pack d (p.coeff d)
  rw [h,coeff_monomial,coeff_map]
  split
  · rw [map_monomial]
    exact simplexMass_monomial _ _
  · simp [simplexMass]

theorem threeGridZeroRawMassN7 {K L Ω ι V : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) {B : ℝ}
    (h : ∀ (ψ : L →+* ℂ) t (a : JetIndex d (J+1)),
      Real.log (max 1 (simplexMass (MvPolynomial.map ψ
        (nodeDerivativePolynomial (zeroWordD (threeGridField (threeGridManyFieldN6 r₁ r₂ g₂)))
          (q t) a.val)))) ≤ B) :
    ∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ
      (threeGridZeroRawF (K:=K) J r₁ r₂ g₂ q s)))) ≤ B := by
  intro φ s
  rw [threeGridZeroRawF,map_rename,MvPolynomial.map_map,threeGridTaylor]
  apply le_trans _ (h (φ.comp (algebraMap L K)) s.1 s.2.1)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl
    ((Q484.Katz.entry77RenameMass _ _).trans (threeGridPackMassN7 _ _ _)))

theorem threeGridZeroRawMassBoundN7 {K L Ω ι V : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) {B M : ℝ} {D Q : ℕ} (hB : 0 ≤ B)
    (hw : ∀ (ψ : L →+* ℂ) i j, simplexMass (MvPolynomial.map ψ
      (threeGridManyFieldN6 r₁ r₂ g₂ i j)) ≤ B)
    (hd : ∀ i j, (threeGridManyFieldN6 r₁ r₂ g₂ i j).totalDegree ≤ D)
    (hq : ∀ (ψ : L →+* ℂ) t, simplexMass (MvPolynomial.map ψ (q t)) ≤ M)
    (hQ : ∀ t, (q t).totalDegree ≤ Q) :
    ∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ
      (threeGridZeroRawF (K:=K) J r₁ r₂ g₂ q s)))) ≤
      Real.log (max 1 ((1 + (d:ℝ) * (Fintype.card (V ⊕ (ι × Fin 3)) * B * ((Q:ℝ)+D)))^J * M)) := by
  apply threeGridZeroRawMassN7
  intro ψ t a
  let W := threeGridManyFieldN6 r₁ r₂ g₂
  have hX (i : Fin d) (j : V ⊕ (ι × Fin 3)) :
      zeroWordD (threeGridField W) i (X j) = threeGridField W i j := by
    rw [zeroWordD_apply,Finset.sum_eq_single j,pderiv_X_self,mul_one]
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb),mul_zero]
    · simp
  have bound := nodeDerivativeBound (A := J) (d := D) (zeroWordD (threeGridField W)) (q t)
    ψ hB (by
      intro i j
      rw [hX]
      cases j with
      | inl j => simpa [threeGridField,simplexMass] using hB
      | inr j => exact hw ψ i j) (by
      intro i j
      rw [hX]
      cases j with
      | inl j => simp [threeGridField]
      | inr j => exact hd i j) (hq ψ t) (hQ t) a.val
        ((Q484.Local.mem_discIndices _ _ _).mpr (Nat.lt_succ_iff.mp a.property))
  apply Real.log_le_log (by positivity)
  apply max_le_max le_rfl
  unfold simplexMass
  rw [support_map_of_injective _ ψ.injective]
  simp only [coeff_map]
  exact bound.2

theorem threeGridZeroFieldMassN7 {L ι V : Type} [Field L] {d : ℕ}
    (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (ψ : L →+* ℂ) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hr : ∀ i j, simplexMass (MvPolynomial.map ψ (r₁ i j)) ≤ B)
    (hs : ∀ i j, simplexMass (MvPolynomial.map ψ (r₂ i j)) ≤ B)
    (hg : ∀ i, ‖ψ (g₂ i)‖ ≤ G) (l : Fin d) (j : ι × Fin 3) :
    simplexMass (MvPolynomial.map ψ (threeGridManyFieldN6 r₁ r₂ g₂ l j)) ≤ (6+G)*B := by
  obtain ⟨i,a⟩ := j
  let f : V → V ⊕ (ι × Fin 3) := Sum.inl
  have h₁ := (Q484.Katz.entry77RenameMass f _).trans (hr i l)
  have h₂ := (Q484.Katz.entry77RenameMass f _).trans (hs i l)
  have hX (b : Fin 3) : simplexMass (X (Sum.inr (i,b)) :
      MvPolynomial (V ⊕ (ι × Fin 3)) ℂ) ≤ 1 := simplexMass_X _
  have hmul (b : Fin 3) : simplexMass (X (Sum.inr (i,b)) *
      rename f (MvPolynomial.map ψ (r₁ i l))) ≤ B :=
    (simplexMass_mul _ _).trans ((mul_le_mul (hX b) h₁ (simplexMass_nonneg _) zero_le_one).trans_eq
      (one_mul B))
  have h6 : simplexMass (6 : MvPolynomial (V ⊕ (ι × Fin 3)) ℂ) ≤ 6 := by
    have hc : C (6 : ℂ) = (6 : MvPolynomial (V ⊕ (ι × Fin 3)) ℂ) := by
      simpa only [Nat.cast_ofNat] using (map_natCast (C : ℂ →+* MvPolynomial (V ⊕ (ι × Fin 3)) ℂ) 6)
    rw [← hc]
    simpa using (simplexMass_C (ι := V ⊕ (ι × Fin 3)) (6 : ℂ))
  fin_cases a <;> simp [threeGridManyFieldN6, map_rename]
  · exact (simplexMass_add _ _).trans ((add_le_add h₂ (hmul 1)).trans (by nlinarith))
  · exact (hmul 2).trans (by nlinarith)
  · have hp := (simplexMass_pow _ 2).trans (pow_le_pow_left₀ (simplexMass_nonneg _) (hX 1) 2)
    have hm := (simplexMass_mul _ _).trans (mul_le_mul h6 hp (simplexMass_nonneg _) (by norm_num))
    have ht := (simplexMass_sub _ _).trans (add_le_add hm
      ((simplexMass_C (ι := V ⊕ (ι × Fin 3)) _).trans (hg i)))
    exact (simplexMass_mul _ _).trans (mul_le_mul (by simpa using ht : _ ≤ 6+G)
      h₁ (simplexMass_nonneg _) (by positivity))

theorem threeGridZeroFieldDegreeN7 {L ι V : Type} [Field L] {d D : ℕ}
    (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (hr : ∀ i j, (r₁ i j).totalDegree ≤ D)
    (hs : ∀ i j, (r₂ i j).totalDegree ≤ D) (l : Fin d) (j : ι × Fin 3) :
    (threeGridManyFieldN6 r₁ r₂ g₂ l j).totalDegree ≤ 2 + D := by
  obtain ⟨i,a⟩ := j
  let f : V → V ⊕ (ι × Fin 3) := Sum.inl
  have h₁ := (totalDegree_rename_le f _).trans (hr i l)
  have h₂ := (totalDegree_rename_le f _).trans (hs i l)
  have h6 : (6 : MvPolynomial (V ⊕ (ι × Fin 3)) L).totalDegree = 0 := by
    have hc : C (6 : L) = (6 : MvPolynomial (V ⊕ (ι × Fin 3)) L) := by
      simpa only [Nat.cast_ofNat] using (map_natCast (C : L →+* MvPolynomial (V ⊕ (ι × Fin 3)) L) 6)
    rw [← hc]
    simpa using (totalDegree_C (σ := V ⊕ (ι × Fin 3)) (6 : L))
  fin_cases a
  · refine (totalDegree_add _ _).trans (max_le (h₂.trans (by omega)) ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (by simp) h₁)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (by simp) h₁)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ h₁)
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_mul _ _).trans ?_
    rw [h6,zero_add]
    exact (totalDegree_pow ..).trans (by simp)

#print axioms threeGridZeroFieldDegreeN7
#print axioms threeGridZeroFieldMassN7
#print axioms threeGridZeroRawMassBoundN7
#print axioms threeGridPackMassN7
#print axioms threeGridZeroRawMassN7
end Q484.MixedSlots
