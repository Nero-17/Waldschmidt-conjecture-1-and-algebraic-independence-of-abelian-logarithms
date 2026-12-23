import Mathlib

open CategoryTheory AlgebraicGeometry Opposite
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {X : Scheme.{0}} (L : X.Modules) (h : Γ(L, ⊤))

def n6SectionStructureAb (Y : Scheme.{0}) : TopCat.Sheaf Ab Y :=
  (sheafCompose _ (forget₂ RingCat Ab)).obj Y.ringCatSheaf

def n6SectionModuleAb : TopCat.Sheaf Ab X :=
  ⟨L.presheaf, L.isSheaf⟩

def n6SectionValue (W : X.Opens) : Γ(L,W) :=
  L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h

theorem n6SectionValue_res {V W : X.Opens} (i : V ⟶ W) :
    L.presheaf.map i.op (n6SectionValue L h W) = n6SectionValue L h V := by
  unfold n6SectionValue
  rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]
  rfl

def n6SectionLinear (W : X.Opens) : Γ(X,W) →ₗ[Γ(X,W)] Γ(L,W) :=
  LinearMap.toSpanSingleton _ _ (n6SectionValue L h W)

theorem n6SectionMul_res {V W : X.Opens} (i : V ⟶ W) (r : Γ(X,W)) :
    L.presheaf.map i.op (r • n6SectionValue L h W) =
      X.presheaf.map i.op r • n6SectionValue L h V := by
  rw [Scheme.Modules.map_smul, n6SectionValue_res]

def n6SectionMu : n6SectionStructureAb X ⟶ n6SectionModuleAb L where
  hom :=
    { app := fun W => AddCommGrpCat.ofHom (n6SectionLinear L h W.unop).toAddMonoidHom
      naturality := by
        intro W V i
        apply ConcreteCategory.hom_ext
        intro r
        exact (n6SectionMul_res L h i.unop r).symm }

theorem n6SectionMu_app (W : X.Opens) (r : Γ(X,W)) :
    (n6SectionMu L h).hom.app (op W) r =
      r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h := rfl

def n6SectionStalkOpen : X.Opens :=
  ⟨interior {x : X | IsIso ((TopCat.Presheaf.stalkFunctor (X := X) Ab x).map
    (n6SectionMu L h).hom)}, isOpen_interior⟩

theorem n6SectionStalkBasis (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Function.Bijective (fun r : Γ(X,W) =>
      r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h) := by
  letI : ∀ x : W, IsIso ((TopCat.Presheaf.stalkFunctor (X := X) Ab x.val).map
      (n6SectionMu L h).hom) := fun x => interior_subset (hw x.property)
  haveI : IsIso ((n6SectionMu L h).hom.app (op W)) :=
    TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso (n6SectionMu L h) W
  exact ConcreteCategory.bijective_of_isIso ((n6SectionMu L h).hom.app (op W))

def n6SectionBasisEquiv (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Γ(X,W) ≃ₗ[Γ(X,W)] Γ(L,W) :=
  LinearEquiv.ofBijective (n6SectionLinear L h W) (n6SectionStalkBasis L h W hw)

theorem n6SectionBasisEquiv_apply (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h)
    (r : Γ(X,W)) : n6SectionBasisEquiv L h W hw r = r • n6SectionValue L h W := rfl

theorem n6SectionCoordinate_res {W V : X.Opens} (hw : W ≤ n6SectionStalkOpen L h)
    (hv : V ≤ W) (s : Γ(L,W)) :
    (n6SectionBasisEquiv L h V (hv.trans hw)).symm
      (L.presheaf.map (homOfLE hv).op s) =
    X.presheaf.map (homOfLE hv).op ((n6SectionBasisEquiv L h W hw).symm s) := by
  apply (n6SectionBasisEquiv L h V (hv.trans hw)).injective
  rw [LinearEquiv.apply_symm_apply, n6SectionBasisEquiv_apply, ← n6SectionMul_res,
    ← n6SectionBasisEquiv_apply L h W hw, LinearEquiv.apply_symm_apply]

#print axioms n6SectionMu_app
#print axioms n6SectionStalkBasis
#print axioms n6SectionCoordinate_res
end
end Q484.Projection
