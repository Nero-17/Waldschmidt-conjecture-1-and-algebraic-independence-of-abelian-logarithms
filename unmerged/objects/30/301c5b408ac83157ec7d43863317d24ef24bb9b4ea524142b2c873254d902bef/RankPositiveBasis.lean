import Mathlib

open scoped TensorProduct
namespace Q484.Height

theorem rankPositiveBasis (F : Type*) [Field F] [CharZero F]
    {G I : Type*} [AddCommGroup G]
    (e : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G)) (P : I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = e i) :
    ∃ b : Module.Basis I F (F ⊗[ℤ] G),
      (∀ i, b i = 1 ⊗ₜ[ℤ] P i) ∧ LinearIndependent ℤ P := by
  classical
  let q := (Submodule.torsion ℤ G).mkQ
  let s := e.constr ℤ P
  have hs (i : I) : s (e i) = P i := by simp [s]
  have hqs : q.comp s = LinearMap.id := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply, hs]
    exact hp i
  have hq (x) : q (s x) = x := DFunLike.congr_fun hqs x
  have ht (a : F) (x : G) : a ⊗ₜ[ℤ] s (q x) = a ⊗ₜ[ℤ] x := by
    have h : s (q x) - x ∈ Submodule.torsion ℤ G := by
      apply (Submodule.Quotient.mk_eq_zero (Submodule.torsion ℤ G)).mp

      change q (s (q x) - x) = 0
      rw [map_sub, hq, sub_self]
    obtain ⟨n, hn⟩ := h
    have hn0 : (n.val : F) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero n.property)
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
    apply (smul_eq_zero.mp (show (n.val : F) • (a ⊗ₜ[ℤ] (s (q x) - x)) = 0 from ?_)).resolve_left hn0
    rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul]
    rw [show n.val • (s (q x) - x) = 0 from hn, TensorProduct.tmul_zero]
  let u := LinearMap.baseChange F s
  let v := LinearMap.baseChange F q
  have huv : Function.LeftInverse v u := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [u, v, hq]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hvu : Function.RightInverse v u := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simpa [u, v] using ht a x
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let t : (F ⊗[ℤ] (G ⧸ Submodule.torsion ℤ G)) ≃ₗ[F] (F ⊗[ℤ] G) := LinearEquiv.ofBijective u ⟨huv.injective, hvu.surjective⟩
  refine ⟨(e.baseChange F).map t, ?_, ?_⟩
  · intro i
    simp [t, u, hs]
    change LinearMap.baseChange F s (1 ⊗ₜ[ℤ] e i) = _
    simp [hs]
  · apply LinearIndependent.of_comp q
    have hh : q ∘ P = e := funext hp
    rw [hh]
    exact e.linearIndependent

#print axioms rankPositiveBasis
end Q484.Height




