import Q484.JointCrystal.CMReferenceAF
import Q484.JointCrystal.CMReferenceHodge
import Q484.Crystal.CMTrdeg

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 2600000

variable {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
  [FiniteDimensional ℚ D]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

private theorem n29BasisOfEntries (ρ : D →ₐ[ℚ] M₂) (u j : D)
    (dim : Module.finrank ℚ D = 4) {a b : K} (hab : a ≠ b)
    (diag : ρ u = !![a,0;0,b]) (h₀ : ρ j 0 0 = 0) (h₁ : ρ j 1 1 = 0)
    (h01 : ρ j 0 1 ≠ 0) (h10 : ρ j 1 0 ≠ 0) :
    ∃ B : Module.Basis (Fin 4) ℚ D, ⇑B = ![1,u,j,u*j] := by
  let v : Fin 4 → D := ![1,u,j,u*j]
  have separate (p q : ℚ) (h : (p:K) + q * a = 0) (g : (p:K) + q * b = 0) :
      p = 0 ∧ q = 0 := by
    have hq : (q:K) * (a-b) = 0 := by linear_combination h - g
    have hz := (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr hab)
    rw [hz,zero_mul,add_zero] at h
    exact ⟨by exact_mod_cast h,by exact_mod_cast hz⟩
  have li : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have h := congrArg ρ hc
    simp only [Fin.sum_univ_succ,v,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_one,
      map_mul ρ u j,diag,map_zero] at h
    have h00 := congrArg (fun X : M₂ => X 0 0) h
    have h11 := congrArg (fun X : M₂ => X 1 1) h
    have htop := congrArg (fun X : M₂ => X 0 1) h
    have hbot := congrArg (fun X : M₂ => X 1 0) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      at h00 h11 htop hbot
    simp [Rat.smul_def,h₀,h₁] at h00 h11 htop hbot
    obtain ⟨hc0,hc1⟩ := separate (c 0) (c 1) h00 h11
    have e : (c 2:K) + c 3 * a = 0 :=
      (mul_eq_zero.mp (show ((c 2:K) + c 3 * a) * ρ j 0 1 = 0 by
        linear_combination htop)).resolve_right h01
    have f : (c 2:K) + c 3 * b = 0 :=
      (mul_eq_zero.mp (show ((c 2:K) + c 3 * b) * ρ j 1 0 = 0 by
        linear_combination hbot)).resolve_right h10
    obtain ⟨hc2,hc3⟩ := separate (c 2) (c 3) e f
    intro i
    fin_cases i <;> assumption
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [dim]),by simp [v]⟩

/- N29cm 在实际 CM 提升和特征基固定后调用 n29CMExactGeneratorField。
   需用同一参考端的有理作用和维数消去 ρ、dim，用二次子域及四元数生成元
   消去 u、j、diag、ht、anti、sq 以及底域和非零证据。仅 p=3 分支将
   AF 的该矩阵元证据填入最后的蕴涵。N29family 沿用此参考端及几何见证。 -/
theorem n29CMExactGeneratorField (k : Type) [Field k] [CharZero k]
    [Algebra k K] [IsScalarTower ℚ k K]
    (ρ : D →ₐ[ℚ] M₂) (dim : Module.finrank ℚ D = 4)
    (u j : D) (a b : K) (ha : a ∈ Set.range (algebraMap k K))
    (hb : b ∈ Set.range (algebraMap k K)) (hab : a ≠ b)
    (diag : ρ u = !![a,0;0,b]) (t q : ℚ)
    (ht : algebraMap ℚ K t = a+b)
    (anti : j*u = (algebraMap ℚ D t-u)*j)
    (sq : j^2 = algebraMap ℚ D q) (hq : q ≠ 0) :
    let J := ρ j
    (∃ B : Module.Basis (Fin 4) ℚ D, ⇑B = ![1,u,j,u*j]) ∧
    J 0 0 = 0 ∧ J 1 1 = 0 ∧ J 0 1 * J 1 0 = algebraMap ℚ K q ∧
    cmOperatorField k ρ = IntermediateField.adjoin k {J 0 1} ∧
    Algebra.trdeg k (cmOperatorField k ρ) ≤ 1 ∧
    (J 0 1 ∈ (⊥ : IntermediateField k K) →
      cmOperatorField k ρ = ⊥ ∧ Algebra.trdeg k (cmOperatorField k ρ) = 0) := by
  intro J
  have scalar (r : ℚ) : ρ (algebraMap ℚ D r) = algebraMap ℚ K r • (1 : M₂) := by
    rw [ρ.commutes,Algebra.algebraMap_eq_smul_one]
    ext i l
    rw [Matrix.smul_apply,Matrix.smul_apply,Algebra.smul_def,smul_eq_mul]
  have swap : J * !![a,0;0,b] = !![b,0;0,a] * J := by
    have h := congrArg ρ anti
    rw [map_mul,map_mul,map_sub,diag,scalar,ht] at h
    have e : (a+b) • (1 : M₂) - !![a,0;0,b] = !![b,0;0,a] := by
      ext i l
      fin_cases i <;> fin_cases l <;> simp
    rw [e] at h
    exact h
  have square : J * J = algebraMap ℚ K q • (1 : M₂) := by
    unfold J
    rw [← map_mul,← pow_two,sq,scalar]
  obtain ⟨h₀,h₁⟩ := cm_anti_diagonal J hab swap
  have prod := congrArg (fun X : M₂ => X 0 0) square
  simp only [Matrix.mul_apply,Fin.sum_univ_two,h₀,zero_mul,zero_add,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at prod
  have hn : algebraMap ℚ K q ≠ algebraMap ℚ K 0 := (algebraMap ℚ K).injective.ne hq
  rw [map_zero] at hn
  have nz := prod.trans_ne hn
  obtain ⟨B,hB⟩ := n29BasisOfEntries ρ u j dim hab diag h₀ h₁
    (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  let F := (⊥ : IntermediateField k K).toSubfield
  let S := Subring.closure (insert J (cmMatrices F : Set M₂))
  have incl : cmMatrices F ≤ S := fun _ h =>
    Subring.subset_closure (Set.mem_insert_of_mem _ h)
  have rat (r : ℚ) : algebraMap ℚ K r ∈ F := by
    rw [IsScalarTower.algebraMap_apply ℚ k K]
    exact IntermediateField.algebraMap_mem _ _
  have hu : ρ u ∈ S := by
    apply incl
    rw [diag]
    intro i l
    fin_cases i <;> fin_cases l
    · exact IntermediateField.mem_bot.mpr ha
    · exact F.zero_mem
    · exact F.zero_mem
    · exact IntermediateField.mem_bot.mpr hb
  have hj : ρ j ∈ S := Subring.subset_closure (Set.mem_insert _ _)
  have base (i : Fin 4) : ρ (B i) ∈ S := by
    rw [hB]
    fin_cases i
    · change ρ 1 ∈ S
      rw [map_one]
      exact S.one_mem
    · exact hu
    · exact hj
    · change ρ (u*j) ∈ S
      rw [map_mul]
      exact S.mul_mem hu hj
  have generated (x : D) : ρ x ∈ S := by
    rw [← B.sum_repr x,map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [Algebra.smul_def,map_mul]
    refine S.mul_mem (incl ?_) (base i)
    rw [scalar]
    intro r l
    rw [Matrix.smul_apply,smul_eq_mul]
    exact F.mul_mem (rat _) ((cmMatrices F).one_mem r l)
  have upper : cmOperatorField k ρ ≤ IntermediateField.adjoin k {J 0 1} := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨x,i,l⟩,rfl⟩
    change ρ x i l ∈ IntermediateField.adjoin k {J 0 1}
    simpa only [bot_sup_eq] using
      cmReferenceGenerator (⊥ : IntermediateField k K) J hab swap (rat q) hn square ρ generated x i l
  have eq : cmOperatorField k ρ = IntermediateField.adjoin k {J 0 1} := by
    refine le_antisymm upper (IntermediateField.adjoin_le_iff.mpr ?_)
    apply Set.singleton_subset_iff.mpr
    exact IntermediateField.subset_adjoin k _ ⟨(j,0,1),rfl⟩
  refine ⟨⟨B,hB⟩,h₀,h₁,prod,eq,cm_subfield_trdeg _ _ upper,?_⟩
  intro af
  have bot : cmOperatorField k ρ = ⊥ :=
    le_bot_iff.mp (upper.trans (IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr af)))
  rw [bot]
  exact ⟨rfl,trdeg_eq_zero (R := k) (A := ↥(⊥ : IntermediateField k K))⟩

#print axioms n29CMExactGeneratorField
end Q484.JointCrystal
