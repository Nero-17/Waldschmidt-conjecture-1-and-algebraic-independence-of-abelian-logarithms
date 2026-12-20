import Mathlib

namespace Q484.Unnumbered

/-- A group of rational points acting by translations on the underlying
Jacobson space. Only the translation law at rational points is needed. -/
theorem translateCoverN6 {X G : Type*} [TopologicalSpace X] [JacobsonSpace X]
    [AddGroup G] (point : G → X) (translate : G → X ≃ₜ X)
    (rational : ∀ x ∈ closedPoints X, ∃ a, point a = x)
    (law : ∀ a b, translate a (point b) = point (a + b))
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    (⋃ a : G, translate a '' U) = Set.univ := by
  obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints hne ho.isLocallyClosed
  obtain ⟨b, hb⟩ := rational u huc
  have h : IsOpen (⋃ a : G, translate a '' U) :=
    isOpen_iUnion fun a => (translate a).isOpenMap U ho
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (Z := (⋃ a : G, translate a '' U)ᶜ) ⟨x, hx⟩ h.isClosed_compl.isLocallyClosed
  obtain ⟨c, hc⟩ := rational y hyc
  apply hy
  refine Set.mem_iUnion.mpr ⟨c - b, point b, hb.symm ▸ hu, ?_⟩
  rw [law, sub_add_cancel, hc]

#print axioms translateCoverN6
end Q484.Unnumbered
