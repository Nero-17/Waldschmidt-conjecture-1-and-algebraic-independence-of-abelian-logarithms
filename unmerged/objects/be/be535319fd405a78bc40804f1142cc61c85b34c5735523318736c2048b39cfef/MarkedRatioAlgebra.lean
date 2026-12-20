import Q484.Geometry.ProperFunctions
import Q484.Projection.Integral
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem markedRegularGlobal (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X.functionField)
    (reg : ∀ x : X, ∃ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a = f) :
    ∃ a : Γ(X,⊤), X.germToFunctionField ⊤ a = f := by
  classical
  choose a ha using reg
  choose U hu s hs using fun x => X.presheaf.exists_germ_eq (a x)
  haveI ne (x : X) : Nonempty (U x) := ⟨⟨x,hu x⟩⟩
  have h (x : X) : X.germToFunctionField (U x) (s x) = f := by
    rw [← X.algebraMap_germ_eq_germToFunctionField (hu x),hs,ha]
  have hg (x : X) : genericPoint X ∈ U x :=
    ((genericPoint_spec X).mem_open_set_iff (U x).isOpen).mpr (by simpa using ne x)
  have cover : (⊤ : X.Opens) ≤ iSup U := by
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hu x⟩
  obtain ⟨b,hb,_⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover s (by
    intro x y
    have hxy : genericPoint X ∈ U x ⊓ U y := ⟨hg x,hg y⟩
    haveI : Nonempty (U x ⊓ U y : X.Opens) := ⟨⟨_,hxy⟩⟩
    apply X.germToFunctionField_injective (U x ⊓ U y)
    change X.presheaf.germ (U x ⊓ U y) (genericPoint X) hxy
      (X.presheaf.map (homOfLE inf_le_left).op (s x)) =
      X.presheaf.germ (U x ⊓ U y) (genericPoint X) hxy
      (X.presheaf.map (homOfLE inf_le_right).op (s y))
    rw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply]
    exact (h x).trans (h y).symm)
  refine ⟨b,?_⟩
  let x := genericPoint X
  have e := congrArg (fun c => X.presheaf.germ (U x) (genericPoint X) (hg x) c) (hb x)
  change X.presheaf.germ (U x) (genericPoint X) (hg x)
    (X.presheaf.map (homOfLE le_top).op b) = _ at e
  rw [X.presheaf.germ_res_apply] at e
  exact e.trans (h x)

theorem markedRatioAlgebra {K : Type} [Field K] (A : AbelianVariety K) :
    letI := Q484.Projection.abelian_integral A
    ∀ f g : A.variety.left.functionField, f ≠ 0 → g ≠ 0 →
    (∀ x : A.variety.left, ∃ a : A.variety.left.presheaf.stalk x,
      algebraMap (A.variety.left.presheaf.stalk x) A.variety.left.functionField a = f / g) →
    ∃ c : K, c ≠ 0 ∧ f = A.variety.left.germToFunctionField ⊤ (baseConstant A.variety c) * g := by
  letI := Q484.Projection.abelian_integral A
  intro f g hf hg reg
  obtain ⟨a,ha⟩ := markedRegularGlobal _ _ reg
  obtain ⟨c,rfl⟩ := A.global_constant a
  refine ⟨c,?_,(div_eq_iff hg).mp ha.symm⟩
  intro hc
  subst c
  apply div_ne_zero hf hg
  rw [← ha]
  simp [baseConstant]

#print axioms markedRatioAlgebra
end Q484.HeightFull
