import JMNSevenInputs
import JMNSevenGen
import JKInputs
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra
theorem jpSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (j : Γ(E.total.left, V) →+* Γ(D.total.left, W))
    (sq : IsPullback (Spec.map (CommRingCat.ofHom j))
      (Spec.map (CommRingCat.ofHom (algebraMap M Γ(D.total.left, W))))
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  letI : Algebra K Γ(D.total.left, W) := ((algebraMap M Γ(D.total.left, W)).comp (algebraMap K M)).toAlgebra
  letI : IsScalarTower K M Γ(D.total.left, W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : CommRingCat.ofHom (algebraMap K Γ(E.total.left, V)) ≫ CommRingCat.ofHom j =
      CommRingCat.ofHom (algebraMap K M) ≫ CommRingCat.ofHom (algebraMap M Γ(D.total.left, W)) := by
    have hinj {U V : CommRingCat.{0}} {f g : U ⟶ V}
        (e : Spec.map f = Spec.map g) : f = g :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective e)
    apply hinj
    rw [Spec.map_comp, Spec.map_comp]
    exact sq.w
  let i : Γ(E.total.left, V) →ₐ[K] Γ(D.total.left, W) := { j with
    commutes' := fun r => congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of Γ(D.total.left, W) => t r) hc }
  obtain ⟨e, he⟩ := tensorSectionIso (S := M) i (jmAffineSections i sq)
  have h := jkInputs E D V W X gen e
  have heq : (fun a => e ((1 : M) ⊗ₜ[K] X a)) = (fun a => j (X a)) := funext fun a => he (X a)
  rw [heq] at h
  exact h
end Q484.Main
