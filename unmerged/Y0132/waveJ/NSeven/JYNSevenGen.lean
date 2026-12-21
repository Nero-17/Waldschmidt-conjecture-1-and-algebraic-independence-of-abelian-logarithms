import Mathlib
open scoped TensorProduct
namespace Q484.Main
theorem jyJointCoordinates {K A B C ι κ : Type*}
    [Field K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (x : ι → A) (y : κ → B)
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (m : (A ⊗[K] B) →ₐ[K] C) (hm : Function.Surjective m) :
    Function.Surjective (MvPolynomial.aeval (R := K)
      (Sum.elim (fun i => m (x i ⊗ₜ[K] (1 : B)))
        (fun j => m ((1 : A) ⊗ₜ[K] y j)))) := by
  let z : ι ⊕ κ → C := Sum.elim (fun i => m (x i ⊗ₜ[K] (1 : B)))
    (fun j => m ((1 : A) ⊗ₜ[K] y j))
  let e := MvPolynomial.aeval (R := K) z
  let l : A →ₐ[K] C := m.comp Algebra.TensorProduct.includeLeft
  let r : B →ₐ[K] C := m.comp Algebra.TensorProduct.includeRight
  have hl : e.comp (MvPolynomial.rename Sum.inl) =
      l.comp (MvPolynomial.aeval (R := K) x) := by
    ext i
    simp [e, z, l]
  have hr : e.comp (MvPolynomial.rename Sum.inr) =
      r.comp (MvPolynomial.aeval (R := K) y) := by
    ext i
    simp [e, z, r]
  intro c
  obtain ⟨t, rfl⟩ := hm c
  change ∃ p, e p = m t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p + q, by rw [map_add, hp, hq, map_add]⟩
  | tmul a b =>
    obtain ⟨p, hp⟩ := hx a
    obtain ⟨q, hq⟩ := hy b
    have hp' : e (MvPolynomial.rename Sum.inl p) = l a := by
      rw [← hp]
      exact DFunLike.congr_fun hl p
    have hq' : e (MvPolynomial.rename Sum.inr q) = r b := by
      rw [← hq]
      exact DFunLike.congr_fun hr q
    refine ⟨MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q, ?_⟩
    rw [map_mul, hp', hq']
    change m (a ⊗ₜ[K] (1 : B)) * m ((1 : A) ⊗ₜ[K] b) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
#print axioms jyJointCoordinates
end Q484.Main
