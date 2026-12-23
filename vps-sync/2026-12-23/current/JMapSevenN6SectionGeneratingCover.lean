import JMapSevenN6SectionBasisBasicOpen

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {X : Scheme.{0}} {I : Type} (L : X.Modules) (t : I → Γ(L,⊤))

theorem n6SectionGeneratingAt [Fintype I] (x : X) (W : X.Opens) (hx : x ∈ W)
    (h : Γ(L,⊤)) (hw : W ≤ n6SectionStalkOpen L h) (c : I → Γ(X,W))
    (gen : ∑ j, c j • n6SectionValue L (t j) W = n6SectionValue L h W) :
    ∃ j, x ∈ n6SectionStalkOpen L (t j) := by
  let E := n6SectionBasisEquiv L h W hw
  let a := fun j => E.symm (n6SectionValue L (t j) W)
  have basis : E 1 = n6SectionValue L h W := by
    unfold E
    rw [n6SectionBasisEquiv_apply,one_smul]
  have eq : ∑ j, c j * a j = 1 := by
    have eq' := congrArg E.symm gen
    rw [← basis,LinearEquiv.symm_apply_apply,map_sum] at eq'
    simp only [map_smul,smul_eq_mul] at eq'
    exact eq'
  let g := X.presheaf.germ W x hx
  have unit : IsUnit (∑ j, g (c j * a j)) := by
    rw [← map_sum,eq,map_one]
    exact isUnit_one
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum unit
  rw [map_mul] at hj
  have basic : x ∈ X.basicOpen (a j) :=
    (X.mem_basicOpen (a j) x hx).mpr (isUnit_of_mul_isUnit_right hj)
  have idOpen : W ⊓ n6SectionStalkOpen L (t j) = X.basicOpen (a j) :=
    n6SectionBasisBasicOpen L (t j) h W hw
  rw [← idOpen] at basic
  exact ⟨j,basic.2⟩

theorem n6SectionGeneratingCover [Finite I]
    (gen : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∃ h : Γ(L,⊤),
      W ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h W ∈
        Submodule.span Γ(X,W) (Set.range (fun j => n6SectionValue L (t j) W))) :
    (⨆ j, n6SectionStalkOpen L (t j)) = ⊤ ∧
      ∀ x : X, ∃ j, x ∈ n6SectionStalkOpen L (t j) := by
  letI := Fintype.ofFinite I
  have cover (x : X) : ∃ j, x ∈ n6SectionStalkOpen L (t j) := by
    obtain ⟨W,hx,h,hw,span⟩ := gen x
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X,W)).mp span
    exact n6SectionGeneratingAt L t x W hx h hw c hc
  refine ⟨top_unique ?_,cover⟩
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr (cover x)

#print axioms n6SectionGeneratingAt
#print axioms n6SectionGeneratingCover
end
end Q484.Projection
