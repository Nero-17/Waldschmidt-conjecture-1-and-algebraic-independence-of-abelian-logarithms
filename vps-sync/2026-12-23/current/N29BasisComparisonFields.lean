import Q484.Crystal.Quaternion
import Q484.JointCrystal.CMReferenceDescent
import Q484.JointCrystal.CMReferenceHodge

namespace Q484.JointCrystal

variable {K D ι : Type} [Field K] [Ring D] [Algebra K D] [IsSimpleRing D]
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) K

/-- Each unital action is faithful by simplicity. The dimension equality
makes it onto, so transporting the given basis spans the full matrix ring. -/
theorem n29BasisActionSpan (dim : Module.finrank K D = 4)
    (b : Module.Basis ι K D) (ρ : D →ₐ[K] Mat₂) :
    Submodule.span K (Set.range (fun i => ρ (b i))) = ⊤ := by
  haveI : Module.Finite K D := Module.finite_of_finrank_pos (by rw [dim]; decide)
  have same : Module.finrank K D = Module.finrank K Mat₂ := by
    rw [dim, Module.finrank_matrix]
    norm_num
  have inj : Function.Injective ρ.toLinearMap := ρ.toRingHom.injective
  have onto : Function.Surjective ρ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp inj
  change Submodule.span K (Set.range (ρ.toLinearMap ∘ ⇑b)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr onto

theorem n29BasisComparisonFields (k : Type) [Field k] [Algebra k K]
    (dim : Module.finrank K D = 4) (b : Module.Basis ι K D)
    (ρ σ : D →ₐ[K] Mat₂) (X : Mat₂) (detX : X.det = 1)
    (hx : ∀ i, X * ρ (b i) = σ (b i) * X) :
    let A := fun i => ρ (b i)
    let B := fun i => σ (b i)
    let F := cmOperatorField k A ⊔ cmOperatorField k B
    Submodule.span K (Set.range A) = ⊤ ∧
    Submodule.span K (Set.range B) = ⊤ ∧
    (∀ Y : Mat₂, Y.det = 1 → (∀ i, Y * A i = B i * Y) → Y = X ∨ Y = -X) ∧
    ∀ i j, IsAlgebraic F (X i j) := by
  intro A B F
  have spanA : Submodule.span K (Set.range A) = ⊤ := n29BasisActionSpan dim b ρ
  have spanB : Submodule.span K (Set.range B) = ⊤ := n29BasisActionSpan dim b σ
  have memA (a : ι) (i j : Fin 2) : A a i j ∈ F := by
    apply (show cmOperatorField k A ≤ F from le_sup_left)
    exact IntermediateField.subset_adjoin k _ ⟨(a,i,j),rfl⟩
  have memB (a : ι) (i j : Fin 2) : B a i j ∈ F := by
    apply (show cmOperatorField k B ≤ F from le_sup_right)
    exact IntermediateField.subset_adjoin k _ ⟨(a,i,j),rfl⟩
  refine ⟨spanA,spanB,?_,cmReferenceDescent F A B memA memB spanA X detX hx⟩
  intro Y detY hy
  exact Q484.Crystal.quaternion_intertwiner_sign A B spanA Y X detY detX hy hx

#print axioms n29BasisActionSpan
#print axioms n29BasisComparisonFields
end Q484.JointCrystal
