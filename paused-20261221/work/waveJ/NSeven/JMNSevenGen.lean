import JLNSevenGen
open scoped TensorProduct
namespace Q484.Main
universe u
theorem tensorSectionIso {R S A C : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (j : A →ₐ[R] C)
    (hC : ∀ (D : Type u) [CommRing D] [Algebra R D] [Algebra S D]
      [IsScalarTower R S D] (k : A →ₐ[R] D),
      ∃! f : C →ₐ[S] D, ∀ a, f (j a) = k a) :
    ∃ e : (S ⊗[R] A) ≃ₐ[S] C, ∀ a, e ((1 : S) ⊗ₜ[R] a) = j a := by
  refine scalarExtensionIso (S := S)
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) j ?_ hC
  intro D _ _ _ _ k
  change ∃! f : (S ⊗[R] A) →ₐ[S] D, ∀ a, f ((1 : S) ⊗ₜ[R] a) = k a
  let l : (S ⊗[R] A) →ₐ[R] D :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S D) k
      (fun _ _ => Commute.all _ _)
  let f : (S ⊗[R] A) →ₐ[S] D :=
    { l.toRingHom with
      commutes' := by
        intro s
        change l (s ⊗ₜ[R] (1 : A)) = algebraMap S D s
        simp [l] }
  have hf : ∀ a, f ((1 : S) ⊗ₜ[R] a) = k a := by
    intro a
    change l ((1 : S) ⊗ₜ[R] a) = k a
    simp [l]
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply DFunLike.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul s a =>
    have h : s ⊗ₜ[R] a =
        algebraMap S (S ⊗[R] A) s * ((1 : S) ⊗ₜ[R] a) := by
      change s ⊗ₜ[R] a = (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul, g.commutes, f.commutes, hg, hf]
#print axioms tensorSectionIso
end Q484.Main
