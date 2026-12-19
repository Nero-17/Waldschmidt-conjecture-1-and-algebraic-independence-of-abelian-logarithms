import Q484.Crystal.ExceptionNeroTensorAction
import Q484.Crystal.ExceptionNeroAddSpan

open scoped TensorProduct
open MulOpposite
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1500000

theorem actionFour {S D K H : Type} [Ring S] [Ring D] [Algebra ℚ D]
    [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (p : Dᵐᵒᵖ →+* Module.End K H) (inclD : S →+* D)
    (ratEnd : (S ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ r, ratEnd (r ⊗ₜ[ℤ] (1:ℚ)) = inclD r)
    (a : S →+ Module.End K H) (ζ j : S)
    (basis : ∀ x : D, ∃ r s t u : ℚ, x = r • (1:D) + s • (2*inclD ζ+1) +
      t • inclD j + u • ((2*inclD ζ+1)*inclD j))
    (one : a 1 = p (op (inclD 1))) (zeta : a ζ = p (op (inclD ζ)))
    (jay : a j = p (op (inclD j))) (prod : a (ζ*j) = p (op (inclD (ζ*j)))) :
    ∀ r, a r = p (op (inclD r)) := by
  letI : Module ℚ (Module.End K H) := Module.compHom _ (algebraMap ℚ K)
  obtain ⟨f,hf⟩ := tensorAction a
  let l := f.comp ratEnd.symm.toAddMonoidHom
  let g : D →+ Module.End K H :=
    { toFun := fun d => p (op d)
      map_zero' := by simp
      map_add' := by intros; simp }
  have hl (s : S) : l (inclD s) = a s := by
    change f (ratEnd.symm (inclD s)) = _
    rw [← agree, ratEnd.symm_apply_apply, hf]
  have cancel (n : ℕ) (hn : n ≠ 0) :
      Function.Injective (fun x : Module.End K H => n • x) := by
    intro x y h
    change n • x = n • y at h
    rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at h
    exact smul_right_injective (Module.End K H) (show (n:K) ≠ 0 by exact_mod_cast hn) h
  let b : Fin 4 → D := ![1, inclD ζ, inclD j, inclD (ζ*j)]
  have hb (i : Fin 4) : l (b i) = g (b i) := by
    have e : l (inclD 1) = g (inclD 1) := (hl 1).trans one
    fin_cases i
    · simpa [b] using e
    · exact (hl ζ).trans zeta
    · exact (hl j).trans jay
    · exact (hl (ζ*j)).trans prod
  intro r
  rw [← hl]
  apply exceptionNeroAddSpan l g cancel b hb
  let M := Submodule.span ℚ (Set.range b)
  have mem (i : Fin 4) : b i ∈ M := Submodule.subset_span ⟨i,rfl⟩
  have h1 : (1:D) ∈ M := mem 0
  have hz : inclD ζ ∈ M := mem 1
  have hj : inclD j ∈ M := mem 2
  have hp : inclD ζ * inclD j ∈ M := by rw [← map_mul]; exact mem 3
  obtain ⟨u,v,w,z,e⟩ := basis (inclD r)
  rw [e]
  refine M.add_mem (M.add_mem (M.add_mem (M.smul_mem u h1) (M.smul_mem v ?_))
    (M.smul_mem w hj)) (M.smul_mem z ?_)
  · rw [two_mul]
    exact M.add_mem (M.add_mem hz hz) h1
  · rw [add_mul, one_mul, mul_assoc, two_mul]
    exact M.add_mem (M.add_mem hp hp) hj

#print axioms actionFour
end Q484.Crystal.NeroFirstCopy
