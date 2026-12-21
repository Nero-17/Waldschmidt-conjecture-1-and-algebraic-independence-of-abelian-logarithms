import Q484.Crystal.PairFixedSourceN7

namespace Q484.Crystal
open Module MulOpposite Polynomial

theorem pairFixedDoubleN7 {F K D H : Type} [Field F] [Field K] [CharZero K]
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
  obtain ⟨A,_,rows,M,a,e,c,gen,cm,ne,swap,hc,nz,sq⟩ :=
    pairFixedCrystalSourceN7 dim b p hp ζ j hζ hj hs w hw σ cl h0 h1 pull
  have sub : (⊥ : IntermediateField σ.fieldRange K).toSubfield ≤
      (⊥ : IntermediateField k K).toSubfield := by
    intro x hx
    change x ∈ (⊥ : IntermediateField σ.fieldRange K) at hx
    obtain ⟨y,rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨t,ht⟩ := y.property
    obtain ⟨s,hs'⟩ := inc t
    exact IntermediateField.mem_bot.mpr ⟨s,hs'.trans ht⟩
  refine ⟨A.toRingHom,fun r => (LinearMap.toMatrix (v r) b (f r)).transpose,
    rows,fun r => (Matrix.det_transpose _).trans (det r),?_,M,a,e,c,gen,?_,ne,swap,sub hc,nz,sq⟩
  · intro r d
    change (LinearMap.toMatrix (v r) b (f r)).transpose * A d = _
    rw [rows, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, comm]
  · intro x hx
    exact fun i l => sub (cm x hx i l)

#print axioms pairFixedDoubleN7
end Q484.Crystal
