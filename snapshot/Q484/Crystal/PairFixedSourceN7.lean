import Q484.Crystal.PairCMFourN7
import Q484.Crystal.ExceptionTwoRepN6
import Q484.Crystal.ExceptionNeroFirstCrystalDiag
import Q484.Crystal.ExceptionNeroFirstQuaternionBasis

namespace Q484.Crystal

theorem pairFixedSourceN7 {K D E : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]
    [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (w : Module.Basis (Fin 2) K E) (ρ : D →ₐ[ℚ] Module.End K E)
    (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : ρ d (w 0) = algebraMap k K z • w 0)
    (h₁ : ρ d (w 1) = (-algebraMap k K z) • w 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q) :
    let A := exceptionTwoRepN6 w ρ
    ∃ (M : Subring D) (j : D) (a b c : K),
      (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
      (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
      a ≠ b ∧ A j * !![a,0;0,b] = !![b,0;0,a] * A j ∧
      c ∈ (⊥ : IntermediateField k K) ∧ c ≠ 0 ∧
      A (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let A := exceptionTwoRepN6 w ρ
  have diag : A d = !![algebraMap k K z,0;0,-algebraMap k K z] := by
    unfold A
    rw [exceptionTwoRepN6_apply]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [LinearMap.toMatrix_apply, h₀, h₁, Finsupp.single_apply, Algebra.smul_def]
  have hzK : algebraMap k K z ≠ -algebraMap k K z := by
    rw [← map_neg]
    exact (algebraMap k K).injective.ne hz
  obtain ⟨M,a,b,c,h⟩ := pairCMSpecialN7 k A d j
    (pairCMFourN7 dim A d j _ hzK diag anti q hq sq) z hz diag anti q hq sq
  exact ⟨M,j,a,b,c,h⟩

#print axioms pairFixedSourceN7

open Module MulOpposite Polynomial NeroFirstCopy

theorem pairFixedCrystalSourceN7 {F K D H : Type} [Field F] [Field K] [CharZero K]
    [IsAlgClosed K] [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (w : F) (hw : w^2 = -3) (σ : F →+* K)
    (cl : K[X] →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-X))
    (pull : let u := (σ w-1)/2
      ∀ P : K[X], p (op ζ) (cl P) = cl (P.comp (C u * X) * derivative (C u * X))) :
    ∃ ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective ρ ∧
      (∀ d, ρ d = (LinearMap.toMatrix b b (p (op d))).transpose) ∧
      ∃ (M : Subring D) (a e c : K),
        (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
        (∀ x ∈ M, ρ x ∈ cmMatrices (⊥ : IntermediateField σ.fieldRange K).toSubfield) ∧
        a ≠ e ∧ ρ j * !![a,0;0,e] = !![e,0;0,a] * ρ j ∧
        c ∈ (⊥ : IntermediateField σ.fieldRange K) ∧ c ≠ 0 ∧
        ρ (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  obtain ⟨ρ,inj,rows,diag⟩ := firstCrystalDiag b p hp ζ (σ w) sq cl h0 h1 pull
  refine ⟨ρ,inj,rows,?_⟩
  let z : σ.fieldRange := ⟨σ w,w,rfl⟩
  have hz : z ≠ -z := by
    intro he
    have h : σ w = -σ w := congrArg (fun x : σ.fieldRange => (x : K)) he
    have hzero : σ w = 0 := by linear_combination h / 2
    rw [hzero] at sq
    norm_num at sq
  obtain ⟨_,anti,_⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  refine pairCMSpecialN7 σ.fieldRange ρ (2*ζ+1) j ?_ z hz diag anti (-1) (by norm_num) ?_
  · intro x
    obtain ⟨r,s,t,u,h⟩ := firstQuaternionBasis ρ ζ j hζ hj hs w hw σ diag dim x
    refine ⟨r,s,t,u,?_⟩
    rw [h]
    simp only [Algebra.smul_def, mul_one, add_mul, mul_assoc, add_assoc]
  · rw [← pow_two, hs, map_neg, map_one]

#print axioms pairFixedCrystalSourceN7
end Q484.Crystal
