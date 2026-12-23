import JMapSevenN6SectionBasisBasicOpen
import Mathlib.AlgebraicGeometry.Properties

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {X : Scheme.{0}} [IsReduced X] (L : X.Modules) (h : Γ(L,⊤))
    {I : Type*} (W : I → X.Opens) (t : I → Γ(L,⊤))
    (cover : (⨆ i, W i) = ⊤) (basis : ∀ i, W i ≤ n6SectionStalkOpen L (t i))

include basis in
private theorem n6LocalSectionZero (i : I) :
    W i ⊓ n6SectionStalkOpen L h = ⊥ ↔ n6SectionValue L h (W i) = 0 := by
  have eq := n6SectionBasisBasicOpen L h (t i) (W i) (basis i)
  let e := n6SectionBasisEquiv L (t i) (W i) (basis i)
  change W i ⊓ n6SectionStalkOpen L h = X.basicOpen (e.symm (n6SectionValue L h (W i))) at eq
  rw [eq,basicOpen_eq_bot_iff]
  change e.symm (n6SectionValue L h (W i)) = 0 ↔ _
  exact map_eq_zero_iff e.symm e.symm.injective

include cover basis in
theorem n6NonzeroSectionChart :
    (n6SectionStalkOpen L h = ⊥ ↔ h = 0) ∧
    (h ≠ 0 → ∃ x : X, x ∈ n6SectionStalkOpen L h) ∧
    (∀ [IrreducibleSpace X], h ≠ 0 → Dense (n6SectionStalkOpen L h : Set X)) := by
  have localZero := n6LocalSectionZero L h W t basis
  have iffZero : n6SectionStalkOpen L h = ⊥ ↔ h = 0 := by
    constructor
    · intro hd
      refine TopCat.Sheaf.eq_of_locally_eq' (n6SectionModuleAb L) W ⊤
        (fun i => homOfLE (le_top : W i ≤ ⊤)) cover.ge h 0 ?_
      intro i
      change n6SectionValue L h (W i) =
        L.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op 0
      rw [map_zero]
      exact (localZero i).mp (by rw [hd,inf_bot_eq])
    · intro hh
      apply le_bot_iff.mp
      intro x hx
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ i, W i by rw [cover]; trivial)
      have hz : W i ⊓ n6SectionStalkOpen L h = ⊥ :=
        (localZero i).mpr (by unfold n6SectionValue; rw [hh,map_zero])
      have hm : x ∈ W i ⊓ n6SectionStalkOpen L h := ⟨hi,hx⟩
      rwa [hz] at hm
  have hit (hn : h ≠ 0) : (n6SectionStalkOpen L h : Set X).Nonempty :=
    (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp (mt iffZero.mp hn)
  refine ⟨iffZero,hit,?_⟩
  intro irr hn
  exact (n6SectionStalkOpen L h).isOpen.dense (hit hn)

#print axioms n6NonzeroSectionChart
end Q484.Projection
