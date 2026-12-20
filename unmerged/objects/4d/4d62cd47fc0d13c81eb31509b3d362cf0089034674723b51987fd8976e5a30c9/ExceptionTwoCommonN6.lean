import Q484.Crystal.ExceptionTwoEndN6
import Q484.Crystal.ExceptionTwoRepN6
import Q484.Crystal.ExceptionTwoReferenceN6
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionTwoCommonN6 [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0})
    (v : ∀ i, E i) (hv : ∀ i, v i ∈ L i) (hn : ∀ i, v i ≠ 0) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i) (ρ i d)
    (p ≠ 3 → ∀ t : Fin 2 → α, Function.Injective (cls ∘ curve ∘ t) →
      (6 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries (N ∘ t)) Finset.univ) + 1) →
    (p = 3 → ∃ (A : D →ₐ[ℚ] Frame K) (d j : D) (z : k) (B : α → Frame K),
      j * j = -1 ∧ j * d = (-d) * j ∧ z ≠ -z ∧
      A d = !![algebraMap k K z,0;0,-algebraMap k K z] ∧
      (∀ i, (B i).det = 1) ∧ (∀ i x, B i * N i x = A x * B i) ∧
      ∀ a : K, a ≠ 0 → A j = !![0,a^2;-(a^2)⁻¹,0] →
      let X := fun i => !![a⁻¹,0;0,a] * B i
      (∀ i, (X i).det = 1 ∧ ∀ l : List Bool,
        X i * N i (l.map (fun t => if t then j else d)).prod =
        (l.map (fun t => if t then !![(0:K),1;-1,0]
          else !![algebraMap k K z,0;0,-algebraMap k K z])).prod * X i) →
      ∀ i, ∀ f : MvPolynomial (Fin 1 × Fin 3) k, ∀ r : Fin 5 → ℕ,
        eval (neroEvenEntry (fun _ : Fin 1 => fiveShears (fun l => (r l : k)))) f ≠ 0 →
        aeval (neroEvenEntry (fun _ : Fin 1 => X i)) f ≠ 0) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N pair three
  refine exceptionTwoEndN6 k p curve cls E H w b e ρ basis span coeff action L hL v hv hn pair ?_
  intro hp
  obtain ⟨A,d,j,z,B,sq,anti,hz,diag,hd,inter,test⟩ := three hp
  have hne : algebraMap k K z ≠ -algebraMap k K z := by
    rw [← map_neg]
    exact (algebraMap k K).injective.ne hz
  obtain ⟨a,ha,hj,words⟩ := exceptionTwoReferenceN6 A d j sq anti (algebraMap k K z) hne diag
  have h := fun i => words (exceptionTwoRepN6 (w i) (ρ i)) (B i) (hd i) (inter i)
  intro i
  refine ⟨!![a⁻¹,0;0,a] * B i,d,j,z,-z,(h i).1,hz,?_,?_,test a ha hj h i⟩
  · rw [map_neg]
    simpa only [exceptionTwoRepN6_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Bool.false_eq_true,if_false] using (h i).2 [false]
  · simpa only [exceptionTwoRepN6_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      if_true] using (h i).2 [true]

#print axioms exceptionTwoCommonN6
end Q484.Crystal

