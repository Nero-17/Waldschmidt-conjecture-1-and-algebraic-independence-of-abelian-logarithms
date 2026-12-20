import Q484.Crystal.PairFixedDoubleN7

namespace Q484.Crystal
open Module MulOpposite Polynomial NeroFirstCopy

theorem pairRealFixedSpanN7 {K D : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (d j : D)
    (z : K) (hz : z ≠ -z) (diag : A d = !![z,0;0,-z])
    (anti : j*d = (-d)*j) (sq : j*j = -1) :
    Submodule.span K (Set.range A) = ⊤ := by
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 A d j sq anti z hz diag
  let S := Submodule.span K (Set.range A)
  have mem (x : D) : A x ∈ S := Submodule.subset_span ⟨x,rfl⟩
  have diagonal (x y : K) (t : D) : !![x,0;0,y] * A t ∈ S := by
    let q := (x-y)/(z - -z)
    have hq : q * (z - -z) = x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
    have eq : !![x,0;0,y] = (x-q*z) • A 1 + q • A d := by
      rw [map_one,diag]
      ext i l
      fin_cases i <;> fin_cases l <;> simp
      <;> linear_combination hq
    rw [eq,add_mul,smul_mul_assoc,smul_mul_assoc,← map_mul,← map_mul]
    exact S.add_mem (S.smul_mem _ (mem _)) (S.smul_mem _ (mem _))
  apply top_unique
  intro m _
  have hm := S.add_mem (diagonal (m 0 0) (m 1 1) 1)
    (diagonal (m 0 1 / a^2) (-(m 1 0)*a^2) j)
  rw [map_one,mul_one,swap] at hm
  convert hm using 1
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_two,ha]
  <;> field_simp

#print axioms pairRealFixedSpanN7

theorem pairRealFixedDoubleN7 {F K D H : Type} [Field F] [Field K] [CharZero K]
    [IsAlgClosed K] [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (w : F) (hw : w^2 = -3) (σ : F →+* K)
    (inc : ∀ x : F, ∃ y : k, algebraMap k K y = σ x)
    (cl : K[X] →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-X))
    (pull : let u := (σ w-1)/2
      ∀ P : K[X], p (op ζ) (cl P) = cl (P.comp (C u * X) * derivative (C u * X)))
    (E : Fin 2 → Type) [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)]
    (v : ∀ r, Basis (Fin 2) K (E r)) (f : ∀ r, E r →ₗ[K] H)
    (u : ∀ r, Dᵐᵒᵖ →+* Module.End K (E r))
    (comm : ∀ r d, (p d).comp (f r) = (f r).comp (u r d))
    (det : ∀ r, (LinearMap.toMatrix (v r) b (f r)).det = 1) :
    ∃ (A : D →+* Matrix (Fin 2) (Fin 2) K) (X : Fin 2 → Matrix (Fin 2) (Fin 2) K),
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
  obtain ⟨A,X,rows,hdet,inter,cm⟩ :=
    pairFixedDoubleN7 dim k b p hp ζ j hζ hj hs w hw σ inc cl h0 h1 pull E v f u comm det
  have sq : (σ w)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  have ne : σ w ≠ -σ w := by
    intro he
    have hzero : σ w = 0 := by linear_combination he / 2
    rw [hzero] at sq
    norm_num at sq
  obtain ⟨R,_,rrows,diag⟩ := firstCrystalDiag b p hp ζ (σ w) sq cl h0 h1 pull
  obtain ⟨_,anti,jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  have eq : (⇑A : D → Matrix (Fin 2) (Fin 2) K) = ⇑R :=
    funext fun d => (rows d).trans (rrows d).symm
  refine ⟨A,X,?_,rows,hdet,inter,cm⟩
  rw [eq]
  exact pairRealFixedSpanN7 R (2*ζ+1) j _ ne diag anti ((pow_two j).symm.trans jsq)

#print axioms pairRealFixedDoubleN7
end Q484.Crystal
