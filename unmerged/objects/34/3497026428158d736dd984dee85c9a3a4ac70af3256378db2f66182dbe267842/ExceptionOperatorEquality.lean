import Q484.Crystal.ExceptionComparisonSquare
import Q484.Crystal.ExceptionEndTransport
import Q484.JointCrystal.CMReferenceAFHodge

namespace Q484.Crystal
open Module TensorProduct Q484.JointCrystal
variable {k K E Q C D : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup E] [Module k E] [AddCommGroup Q] [Module k Q]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- Equality inside the ambient field, before taking any compositum. -/
theorem exceptionOperatorEquality {ι κ : Type}
    (b : Basis (Fin 2) k E) (d : Basis (Fin 2) k Q) (q : Q ≃ₗ[k] E)
    (source : C ≃ₗ[K] (K ⊗[k] E)) (target : D ≃ₗ[K] (K ⊗[k] Q))
    (pull : D →ₗ[K] C)
    (natural : ∀ x, q.toLinearMap.baseChange K (target x) = source (pull x))
    (u : ι → Module.End K C) (v : κ → Module.End K D) (σ : ι ≃ κ)
    (square : ∀ i x, u i (pull x) = pull (v (σ i) x)) :
    cmOperatorField k (fun i => LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
      (source.toLinearMap.comp ((u i).comp source.symm.toLinearMap))) =
    cmOperatorField k (fun j => LinearMap.toMatrix (d.baseChange K) (d.baseChange K)
      (target.toLinearMap.comp ((v j).comp target.symm.toLinearMap))) := by
  let M := fun (_ : Unit) i => LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
    (source.toLinearMap.comp ((u i).comp source.symm.toLinearMap))
  let N := fun (_ : Unit) j => LinearMap.toMatrix (d.baseChange K) (d.baseChange K)
    (target.toLinearMap.comp ((v j).comp target.symm.toLinearMap))
  change cmOperatorField k (M ()) = cmOperatorField k (N ())
  rw [← cmReferenceAFSingleton k M (), ← cmReferenceAFSingleton k N ()]
  exact exceptionQuotient k M N {()} (fun _ => σ) (fun _ => exceptionInversePullback b d q)
    (fun _ _ i => exceptionComparisonSquare b d q source target pull natural
      (u i) (v (σ i)) (square i))

open CategoryTheory

theorem exceptionOperatorEqualityOfQuotient
    {S : Type*} [Category.{0} S] [Preadditive S] [CategoryTheory.Linear ℚ S]
    {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ X) (n : ℚ) (hn : n ≠ 0)
    (fg : f ≫ g = n • 𝟙 X) (gf : g ≫ f = n • 𝟙 Y) (e : Y ≅ Z)
    (b : Basis (Fin 2) k E) (d : Basis (Fin 2) k Q) (q : Q ≃ₗ[k] E)
    (source : C ≃ₗ[K] (K ⊗[k] E)) (target : D ≃ₗ[K] (K ⊗[k] Q))
    (pull : D →ₗ[K] C)
    (natural : ∀ x, q.toLinearMap.baseChange K (target x) = source (pull x))
    (u : CategoryTheory.End X → Module.End K C) (v : CategoryTheory.End Z → Module.End K D)
    (square : ∀ (i : CategoryTheory.End X) (j : CategoryTheory.End Z), i.asHom ≫ (f ≫ e.hom) = (f ≫ e.hom) ≫ j.asHom →
      ∀ x, u i (pull x) = pull (v j x)) :
    cmOperatorField k (fun i => LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
      (source.toLinearMap.comp ((u i).comp source.symm.toLinearMap))) =
    cmOperatorField k (fun j => LinearMap.toMatrix (d.baseChange K) (d.baseChange K)
      (target.toLinearMap.comp ((v j).comp target.symm.toLinearMap))) := by
  obtain ⟨σ,hσ⟩ := exceptionEndTransport f g n hn fg gf e
  exact exceptionOperatorEquality b d q source target pull natural u v σ.toEquiv
    (fun i => square i (σ i) (hσ i))

#print axioms exceptionOperatorEquality
#print axioms exceptionOperatorEqualityOfQuotient
end Q484.Crystal
