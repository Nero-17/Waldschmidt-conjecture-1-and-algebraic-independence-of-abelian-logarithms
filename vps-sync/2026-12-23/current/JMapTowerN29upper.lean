import Mathlib

namespace Q484.Height.N29
open Matrix IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem generatedBound (K : Type) [Field K] [Algebra K L]
    {I : Type} [Fintype I] (x : I → L) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ Fintype.card I := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have he : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ht : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range y)) E := by
    rw [he]
    exact ⟨fun a => isAlgebraic_algebraMap (A := E) (⟨a, by simp⟩ : (⊤ : IntermediateField K E))⟩
  letI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp ht
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range y)).trans
    (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype I))

private theorem invEntries (E : IntermediateField K L) (A : Matrix (Fin 2) (Fin 2) L)
    (h : ∀ i j, A i j ∈ E) : ∀ i j, A⁻¹ i j ∈ E := by
  have hd : A.det ∈ E := by
    rw [det_fin_two]
    exact E.sub_mem (E.mul_mem (h _ _) (h _ _)) (E.mul_mem (h _ _) (h _ _))
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply E.mul_mem (E.inv_mem hd)
  rw [adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact E.neg_mem (h 0 1)
  · exact E.neg_mem (h 1 0)
  · exact h 0 0

theorem upper {ι : Type} (B : ι → Matrix (Fin 2) (Fin 2) K)
    (P : Matrix (Fin 2) (Fin 2) L) (hp : IsUnit P.det)
    (M : ι → Matrix (Fin 2) (Fin 2) L)
    (hm : ∀ a, M a = P * (B a).map (algebraMap K L) * P⁻¹) :
    Algebra.trdeg K (IntermediateField.adjoin K
      {z : L | ∃ a i j, M a i j = z}) ≤ 3 := by
  classical
  obtain ⟨r, s, hn⟩ : ∃ r s, P r s ≠ 0 := by
    by_contra! h
    have hz : P = 0 := by ext i j; exact h i j
    simp [hz] at hp
  let c := (P r s)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hn
  letI : Invertible c := invertibleOfNonzero hc
  let A := c • P
  let I := {p : Fin 2 × Fin 2 // p ≠ (r,s)}
  let x : I → L := fun p => A p.val.1 p.val.2
  let E := IntermediateField.adjoin K (Set.range x)
  have ha : ∀ i j, A i j ∈ E := by
    intro i j
    by_cases h : (i,j) = (r,s)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simpa [A, c, hn] using E.one_mem
    exact IntermediateField.subset_adjoin K _ ⟨⟨(i,j),h⟩,rfl⟩
  have hle : IntermediateField.adjoin K {z : L | ∃ a i j, M a i j = z} ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,i,j,rfl⟩
    have eq : M a = A * (B a).map (algebraMap K L) * A⁻¹ := by
      unfold A
      rw [hm, Matrix.inv_smul P c hp, invOf_eq_inv, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [eq, Matrix.mul_apply]
    apply E.sum_mem
    intro k _
    apply E.mul_mem _ (invEntries E A ha k j)
    rw [Matrix.mul_apply]
    exact E.sum_mem fun l _ => E.mul_mem (ha i l) (E.algebraMap_mem _)
  have hi : Fintype.card I = 3 := by
    change Fintype.card {p : Fin 2 × Fin 2 // ¬ p = (r,s)} = 3
    rw [Fintype.card_subtype_compl (fun p => p = (r,s)), Fintype.card_subtype_eq]
    simp
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans
      ((generatedBound K x).trans (by rw [hi]; norm_num))


private abbrev Mat (F : Type) := Matrix (Fin 2) (Fin 2) F

/-- A single change of basis for the whole representation. -/
theorem inner (f : Mat L ≃ₐ[L] Mat L) :
    ∃ P : Mat L, IsUnit P.det ∧ ∀ X, f X = P * X * P⁻¹ := by
  let e : Fin 2 → Fin 2 → Mat L := fun i j => Matrix.single i j 1
  obtain ⟨r,s,hn⟩ : ∃ r s, f (e 0 0) r s ≠ 0 := by
    by_contra! h
    have hz : f (e 0 0) = 0 := by ext i j; exact h i j
    have hh := f.injective (hz.trans (map_zero f).symm)
    simpa [e] using congrArg (fun X : Mat L => X 0 0) hh
  let P : Mat L := Matrix.of fun i j => f (e j 0) i s
  let Q : Mat L := Matrix.of fun i j => f (e 0 i) r j
  let d := f (e 0 0) r s
  have hq : Q * P = d • (1 : Mat L) := by
    ext i j
    change (f (e 0 i) * f (e j 0)) r s = _
    rw [← map_mul]
    by_cases h : i = j
    · subst j
      simp [e,d]
    · have hz : e 0 i * e j 0 = 0 := by
        unfold e
        exact Matrix.single_mul_single_of_ne _ _ _ _ h _
      simp [hz,h]
  have hp : IsUnit P.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := d⁻¹ • Q)
    rw [smul_mul_assoc, hq, smul_smul, inv_mul_cancel₀ hn, one_smul]
  refine ⟨P,hp,fun X => ?_⟩
  have he : f X * P = P * X := by
    ext i j
    have hx : X * e j 0 = ∑ k, X k j • e k 0 := by
      ext a b
      by_cases h : b = 0
      · subst b
        simp [e, Matrix.mul_apply, Matrix.sum_apply, Matrix.single]
      · simp [e, Matrix.mul_apply, Matrix.sum_apply, Matrix.single, Ne.symm h]
    change (f X * f (e j 0)) i s = _
    rw [← map_mul, hx, map_sum, Matrix.sum_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ hp]

theorem upperOfRealizations {D ι : Type} [Ring D] [Algebra L D]
    (fixed actual : D ≃ₐ[L] Mat L) (x : ι → D) (B : ι → Mat K)
    (hb : ∀ a, fixed (x a) = (B a).map (algebraMap K L)) :
    Algebra.trdeg K (IntermediateField.adjoin K
      {z : L | ∃ a i j, actual (x a) i j = z}) ≤ 3 := by
  obtain ⟨P,hp,h⟩ := inner (fixed.symm.trans actual)
  apply upper B P hp (fun a => actual (x a))
  intro a
  simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hb] using
    (show actual (x a) = P * fixed (x a) * P⁻¹ from by
      simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using h (fixed (x a)))

private noncomputable def splitAction {D : Type} [Ring D] [Algebra L D] [IsSimpleRing D]
    [FiniteDimensional L D] (hd : Module.finrank L D = 4) (ρ : D →ₐ[L] Mat L) :
    D ≃ₐ[L] Mat L := by
  have hi : Function.Injective ρ := ρ.toRingHom.injective
  have he : Module.finrank L D = Module.finrank L (Mat L) := by
    simp [Mat, Module.finrank_matrix, hd]
  exact AlgEquiv.ofBijective ρ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
      (f := ρ.toLinearMap)).mp hi⟩

/-- Apply to the scalar extension of the quaternion algebra and its two actions. -/
theorem upperOfSimpleActions {D ι : Type} [Ring D] [Algebra L D] [IsSimpleRing D]
    [FiniteDimensional L D] (hd : Module.finrank L D = 4)
    (fixed actual : D →ₐ[L] Mat L) (x : ι → D) (B : ι → Mat K)
    (hb : ∀ a, fixed (x a) = (B a).map (algebraMap K L)) :
    Algebra.trdeg K (IntermediateField.adjoin K
      {z : L | ∃ a i j, actual (x a) i j = z}) ≤ 3 :=
  upperOfRealizations (splitAction hd fixed) (splitAction hd actual) x B hb

end Q484.Height.N29
