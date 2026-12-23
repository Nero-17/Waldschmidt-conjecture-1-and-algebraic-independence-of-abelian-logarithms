import JMapSevenN6SectionStalkBasis

open CategoryTheory AlgebraicGeometry Opposite
open TopCat.Presheaf
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

private theorem n6LocalStalkIso {Y : TopCat.{0}} {F G : Y.Presheaf Ab.{0}}
    (f : F ⟶ G) (U : TopologicalSpace.Opens Y)
    (h : ∀ V ≤ U, Function.Bijective (f.app (op V)))
    (x : Y) (hx : x ∈ U) : IsIso ((stalkFunctor Ab x).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    obtain ⟨V,hV,hxV,s,rfl⟩ := F.exists_le_germ_eq a hx
    obtain ⟨W,_,hxW,t,rfl⟩ := F.exists_le_germ_eq b hx
    rw [stalkFunctor_map_germ_apply,stalkFunctor_map_germ_apply] at hab
    obtain ⟨D,hxD,i,j,he⟩ := G.germ_eq x hxV hxW _ _ hab
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← f.naturality,← f.naturality,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at he
    have same := (h D (i.le.trans hV)).1 he
    exact (F.germ_res_apply i x hxD s).symm.trans
      ((congrArg (fun z => F.germ D x hxD z) same).trans (F.germ_res_apply j x hxD t))
  · intro b
    obtain ⟨V,hV,hxV,t,rfl⟩ := G.exists_le_germ_eq b hx
    obtain ⟨s,hs⟩ := (h V hV).2 t
    exact ⟨F.germ V x hxV s,by rw [stalkFunctor_map_germ_apply,hs]⟩

variable {X : Scheme.{0}} (L : X.Modules) (h t : Γ(L,⊤))

private theorem n6CoeffUnit {W : X.Opens} (hw : W ≤ n6SectionStalkOpen L t)
    (V : X.Opens) (hv : V ≤ W) :
    let a := (n6SectionBasisEquiv L t W hw).symm (n6SectionValue L h W)
    IsUnit (X.presheaf.map (homOfLE hv).op a) ↔
      Function.Bijective (fun r : Γ(X,V) => r • n6SectionValue L h V) := by
  intro a
  let E := n6SectionBasisEquiv L t V (hv.trans hw)
  let b := X.presheaf.map (homOfLE hv).op a
  have hb : E.symm (n6SectionValue L h V) = b := by
    have eq := n6SectionCoordinate_res L t hw hv (n6SectionValue L h W)
    rw [n6SectionValue_res] at eq
    exact eq
  have mul : E ∘ (fun r : Γ(X,V) => r * b) =
      (fun r : Γ(X,V) => r • n6SectionValue L h V) := by
    funext r
    change E (r • b) = _
    rw [map_smul,← hb,LinearEquiv.apply_symm_apply]
  change IsUnit b ↔ _
  rw [IsUnit.isUnit_iff_mulRight_bijective,← mul]
  exact (Function.Bijective.of_comp_iff' E.bijective _).symm

theorem n6SectionBasisBasicOpen (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L t) :
    let a := (n6SectionBasisEquiv L t W hw).symm (n6SectionValue L h W)
    W ⊓ n6SectionStalkOpen L h = X.basicOpen a := by
  intro a
  apply le_antisymm
  · let V := W ⊓ n6SectionStalkOpen L h
    have hv : V ≤ W := inf_le_left
    have unit : IsUnit (X.presheaf.map (homOfLE hv).op a) :=
      (n6CoeffUnit L h t hw V hv).mpr (n6SectionStalkBasis L h V inf_le_right)
    have eq := X.basicOpen_of_isUnit unit
    rw [Scheme.basicOpen_res] at eq
    exact (inf_eq_left.mp eq)
  · have hW := X.basicOpen_le a
    refine le_inf hW ?_
    refine interior_maximal (s := {x : X | IsIso ((stalkFunctor (X := X) Ab x).map
      (n6SectionMu L h).hom)}) ?_ (X.basicOpen a).isOpen
    intro x hx
    refine n6LocalStalkIso (n6SectionMu L h).hom (X.basicOpen a) ?_ x hx
    intro V hv
    have unit : IsUnit (X.presheaf.map (homOfLE hW).op a) :=
      X.toRingedSpace.isUnit_res_basicOpen a
    have us : IsUnit (X.presheaf.map (homOfLE (hv.trans hW)).op a) := by
      have res : X.presheaf.map (homOfLE hv).op
          (X.presheaf.map (homOfLE hW).op a) =
          X.presheaf.map (homOfLE (hv.trans hW)).op a := by
        rw [← ConcreteCategory.comp_apply,← X.presheaf.map_comp]
        rfl
      rw [← res]
      exact unit.map (X.presheaf.map (homOfLE hv).op).hom
    exact (n6CoeffUnit L h t hw V (hv.trans hW)).mp us

#print axioms n6SectionBasisBasicOpen
end
end Q484.Projection
