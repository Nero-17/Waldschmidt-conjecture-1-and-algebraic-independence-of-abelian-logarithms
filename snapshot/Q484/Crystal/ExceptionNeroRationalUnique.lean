import Q484.Crystal.ExceptionNeroTensorAction
import Q484.Crystal.ExceptionNeroTensorClear

open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy

theorem rationalUnique {S D H : Type} [Ring S] [Ring D] [Ring H]
    [Algebra ℚ D] [Algebra ℚ H] (a : S →+ H)
    (e : (S ⊗[ℤ] ℚ) ≃+ D) (i : S →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s) :
    ∃! f : D →+ H, ∀ s, f (i s) = a s := by
  obtain ⟨g,hg⟩ := tensorAction a
  let f := g.comp e.symm.toAddMonoidHom
  have hf (s : S) : f (i s) = a s := by
    change g (e.symm (i s)) = a s
    rw [← agree, e.symm_apply_apply, hg]
  refine ⟨f,hf,?_⟩
  intro u hu
  apply AddMonoidHom.ext
  intro d
  obtain ⟨n, hn, s, hs⟩ := integral_tensor_clear (e.symm d)
  have hd : i s = n • d := by rw [← agree, hs, map_nsmul, e.apply_symm_apply]
  have he : (n : ℚ) • u d = (n : ℚ) • f d := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      ← map_nsmul, ← hd, hu, hf]
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := congrArg (fun z : H => (n : ℚ)⁻¹ • z) he
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using h

#print axioms rationalUnique
end Q484.Crystal.NeroFirstCopy
