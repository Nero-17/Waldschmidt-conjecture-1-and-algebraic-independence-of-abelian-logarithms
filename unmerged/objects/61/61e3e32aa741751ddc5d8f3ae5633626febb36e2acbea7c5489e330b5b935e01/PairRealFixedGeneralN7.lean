import Q484.Crystal.PairCMFourN7
import Q484.Crystal.ExceptionNeroFirstCrystalRing

namespace Q484.Crystal
open Module MulOpposite NeroFirstCopy

theorem pairRealFixedGeneralSpanN7 {K D : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (d j : D)
    (z : K) (hz : z ≠ -z) (diag : A d = !![z,0;0,-z])
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q) :
    Submodule.span K (Set.range A) = ⊤ := by
  have swap : A j * !![z,0;0,-z] = !![-z,0;0,z] * A j := by
    have h := congrArg A anti
    rw [map_mul, map_mul, map_neg, diag] at h
    rw [h]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  obtain ⟨h₀,h₁⟩ := cm_anti_diagonal (A j) hz swap
  have hsq : A j * A j = q • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [← map_mul,sq,A.commutes,Algebra.smul_def,mul_one]
  have h := congrArg (fun T : Matrix (Fin 2) (Fin 2) K => T 0 0) hsq
  simp [Matrix.mul_apply,Fin.sum_univ_two,h₀,Rat.smul_def] at h
  have hn : A j 0 1 * A j 1 0 ≠ 0 := by
    rw [h]
    exact_mod_cast hq
  obtain ⟨h01,h10⟩ := mul_ne_zero_iff.mp hn
  let S := Submodule.span K (Set.range A)
  have mem (x : D) : A x ∈ S := Submodule.subset_span ⟨x,rfl⟩
  have diagonal (x y : K) (t : D) : !![x,0;0,y] * A t ∈ S := by
    let q := (x-y)/(z - -z)
    have hq : q * (z - -z) = x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
    have eq : !![x,0;0,y] = (x-q*z) • A 1 + q • A d := by
      rw [map_one,diag]
      ext i l
      fin_cases i <;> fin_cases l <;> simp
      <;> first | ring1 | linear_combination hq
    rw [eq,add_mul,smul_mul_assoc,smul_mul_assoc,← map_mul,← map_mul]
    exact S.add_mem (S.smul_mem _ (mem _)) (S.smul_mem _ (mem _))
  apply top_unique
  intro m _
  have hm := S.add_mem (diagonal (m 0 0) (m 1 1) 1)
    (diagonal (m 0 1 / A j 0 1) (m 1 0 / A j 1 0) j)
  rw [map_one,mul_one] at hm
  have eq : m = !![m 0 0,0;0,m 1 1] +
      !![m 0 1 / A j 0 1,0;0,m 1 0 / A j 1 0] * A j := by
    ext i l
    rw [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases l <;>
      simp [h₀,h₁,div_mul_cancel₀ _ h01,div_mul_cancel₀ _ h10]
  exact eq.symm ▸ hm

#print axioms pairRealFixedGeneralSpanN7

theorem pairRealFixedGeneralN7 {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : p (op d) (b 0) = algebraMap k K z • b 0)
    (h₁ : p (op d) (b 1) = (-algebraMap k K z) • b 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q)
    (E : Fin 2 → Type) [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)]
    (v : ∀ r, Basis (Fin 2) K (E r)) (f : ∀ r, E r →ₗ[K] H)
    (u : ∀ r, Dᵐᵒᵖ →+* Module.End K (E r))
    (comm : ∀ r d, (p d).comp (f r) = (f r).comp (u r d))
    (det : ∀ r, (LinearMap.toMatrix (v r) b (f r)).det = 1) :
    ∃ (A : D →+* Matrix (Fin 2) (Fin 2) K) (X : Fin 2 → Matrix (Fin 2) (Fin 2) K),
      X = (fun r => (LinearMap.toMatrix (v r) b (f r)).transpose) ∧
      Submodule.span K (Set.range A) = ⊤ ∧
      (∀ d, A d = (LinearMap.toMatrix b b (p (op d))).transpose) ∧
      (∀ r, (X r).det = 1) ∧
      (∀ r d, X r * A d =
        (LinearMap.toMatrix (v r) (v r) (u r (op d))).transpose * X r) ∧
      ∃ (M : Subring D) (a e c : K),
        (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
        (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
        a ≠ e ∧ A j * !![a,0;0,e] = !![e,0;0,a] * A j ∧
        c ∈ (⊥ : IntermediateField k K) ∧ c ≠ 0 ∧
        A (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨A,_,rows⟩ := firstCrystalRing b p hp
  have diag : A d = !![algebraMap k K z,0;0,-algebraMap k K z] := by
    rw [rows]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [LinearMap.toMatrix_apply,h₀,h₁,Algebra.smul_def]
  have ne : algebraMap k K z ≠ -algebraMap k K z := by
    rw [← map_neg]
    exact (algebraMap k K).injective.ne hz
  have spanA := pairRealFixedGeneralSpanN7 A d j _ ne diag anti q hq sq
  have cm := pairCMSpecialN7 k A d j
    (pairCMFourN7 dim A d j _ ne diag anti q hq sq) z hz diag anti q hq sq
  refine ⟨A.toRingHom,fun r => (LinearMap.toMatrix (v r) b (f r)).transpose,
    rfl,spanA,rows,fun r => (Matrix.det_transpose _).trans (det r),?_,cm⟩
  intro r x
  change (LinearMap.toMatrix (v r) b (f r)).transpose * A x = _
  rw [rows, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, comm]

#print axioms pairRealFixedGeneralN7
end Q484.Crystal

