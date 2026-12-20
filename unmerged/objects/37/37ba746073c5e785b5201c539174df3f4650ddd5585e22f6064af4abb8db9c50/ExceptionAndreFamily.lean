import Q484.Crystal.ExceptionPrimeBranches
import Q484.Crystal.ExceptionAndreColumn

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem exceptionAndreFamily {prime : ℕ} [Fact prime.Prime]
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    ∀ (x : Finset α → K),
    (∀ s : Finset α, s.Nonempty → ExceptionCanonicalSupply k N s prime (x s)) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    exceptional.Subsingleton ∧
    ∀ i ∈ exceptional, x {i} ∉ (⊥ : IntermediateField k K) := by
  intro N x supply exceptional
  let B := fun i => LinearMap.toMatrix (w i) (b i) (e i).toLinearMap
  let U := fun i d => LinearMap.toMatrix (b i) (b i) (u i d)
  have hd (i : α) : (B i).det ≠ 0 := by
    have h : B i * LinearMap.toMatrix (b i) (w i) (e i).symm.toLinearMap = 1 := by
      unfold B
      rw [← LinearMap.toMatrix_comp]
      simp
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h'
    exact left_ne_zero_of_mul_eq_one h'
  have he (i : α) (d : κ) : B i * N i d = U i d * B i := by
    unfold B N U
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    apply congrArg (LinearMap.toMatrix (w i) (b i))
    ext z
    exact (e i).apply_symm_apply _
  have hl (i : α) (hi : i ∈ exceptional) : cmHodgeLine k (B i) :=
    (exceptionAndreColumn k (w i) (b i) (e i)).mpr hi
  have one := (exceptionAllPrimes k N (prime:=prime) (fun s hs => ⟨x s,supply s hs⟩)).2.2
  constructor
  · intro i hi j hj
    exact one ⟨B i,U i,hd i,ha i,he i,hl i hi⟩ ⟨B j,U j,hd j,ha j,he j,hl j hj⟩
  · intro i hi hx
    have h := (exceptionSupplyBounds k N {i} (supply {i} (Finset.singleton_nonempty i))).2.2 hx
    have hset : (⋃ j ∈ ({i} : Finset α), endoEntries N j) = endoEntries N i := by
      ext z
      simp
    have hc : ((3 * ({i} : Finset α).card : ℕ) : Cardinal) = 3 := by simp
    rw [periodField, hset, hc] at h
    exact cmHodgeFull k (B i) (hd i) (U i) (N i) (ha i) (he i) h.ge (hl i hi)

#print axioms exceptionAndreFamily
end Q484.Crystal
