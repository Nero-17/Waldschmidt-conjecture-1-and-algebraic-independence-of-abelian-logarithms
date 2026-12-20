import Q484.Crystal.ExceptionFourGroupUnit
import Q484.Crystal.ExceptionFourEventualSupport
namespace Q484.Crystal
open Q484.Stopping Filter
variable {ι Λ Z U : Type} [Fintype ι] [Fintype Λ] {M C : Λ → Type}
    [∀ l, Fintype (M l)] [∀ l, Fintype (C l)]

theorem exceptionFourSourceUnits
    (h : ι → ℂ) (T : U → ((ι → ℂ) →L[ℂ] (ι → ℂ)))
    (b : ∀ l, M l → ι → ℚ) (v : ∀ l, M l → C l → ℂ)
    (f : (Σ l, C l) → U → ℂ) (hf : LinearIndependent ℂ f)
    (source : ∀ u, T u h = ∑ z : Σ l, C l, f z u •
      (fun i => ∑ j, v z.1 j z.2 * (b z.1 j i : ℂ))) :
    ∀ l, ∀ a : C l, ∃ A ∈ Submodule.span ℂ (Set.range T),
      A h = (fun i => ∑ j, v l j a * (b l j i : ℂ)) := by
  let ev : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun A => A h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let V : (Σ l, C l) → ι → ℂ := fun z i => ∑ j, v z.1 j z.2 * (b z.1 j i : ℂ)
  let S := (Submodule.span ℂ (Set.range T)).map ev
  have hv : ∀ z, V z ∈ S := by
    apply exceptionFourSeparate f hf
    intro u
    exact ⟨T u,Submodule.subset_span ⟨u,rfl⟩,source u⟩
  exact fun l a => hv ⟨l,a⟩

#print axioms exceptionFourSourceUnits
end Q484.Crystal
