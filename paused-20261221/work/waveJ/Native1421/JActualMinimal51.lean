import Mathlib
namespace Q484.Perimeter

theorem minimalHull51 (V : Set (ℝ × ℝ)) (hf : V.Finite) (hn : V.Nonempty) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧ S.Nonempty ∧ S ⊆ V ∧
      convexHull ℝ S = convexHull ℝ V ∧ ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p}) := by
  classical
  let P : ℕ → Prop := fun n => ∃ T : Finset (ℝ × ℝ), T.card = n ∧
    (↑T : Set (ℝ × ℝ)) ⊆ V ∧ convexHull ℝ (↑T : Set (ℝ × ℝ)) = convexHull ℝ V
  have hex : ∃ n, P n := ⟨hf.toFinset.card,hf.toFinset,rfl,by simp,by simp⟩
  obtain ⟨T,hcard,hsub,hhull⟩ := Nat.find_spec hex
  have hne : (↑T : Set (ℝ × ℝ)).Nonempty := by
    by_contra hempty
    obtain ⟨x,hx⟩ := hn
    have hx' := subset_convexHull ℝ V hx
    rw [← hhull, Set.not_nonempty_iff_eq_empty.mp hempty] at hx'
    simpa using hx'
  refine ⟨↑T,T.finite_toSet,hne,hsub,hhull,?_⟩
  intro p hp hmem
  have hpT : p ∈ T := hp
  have herase : (↑(T.erase p) : Set (ℝ × ℝ)) = (↑T : Set (ℝ × ℝ)) \ {p} := by
    ext x
    simp [Finset.mem_erase,and_comm]
  have hsmall : (↑(T.erase p) : Set (ℝ × ℝ)) ⊆ (↑T : Set (ℝ × ℝ)) :=
    fun _ hx => Finset.mem_of_mem_erase hx
  have hlarge : (↑T : Set (ℝ × ℝ)) ⊆ convexHull ℝ (↑(T.erase p) : Set (ℝ × ℝ)) := by
    rw [herase]
    intro x hx
    by_cases hxp : x = p
    · subst x
      exact hmem
    · exact subset_convexHull ℝ _ ⟨hx,hxp⟩
  have hlt : (T.erase p).card < Nat.find hex := by
    rw [← hcard, Finset.card_erase_of_mem hpT]
    have hpos := Finset.card_pos.mpr ⟨p,hpT⟩
    omega
  apply Nat.find_min hex hlt
  refine ⟨T.erase p,rfl,hsmall.trans hsub,?_⟩
  rw [← hhull]
  exact le_antisymm (convexHull_mono hsmall) (convexHull_min hlarge (convex_convexHull ℝ _))

theorem exposedOrigin51 (S : Set (ℝ × ℝ)) (hs : S.Finite) (hne : S.Nonempty) :
    ∃ t : ℝ, ∃ O ∈ S, ∀ P ∈ S, P ≠ O →
      0 < (P.1-O.1) + t * (P.2-O.2) := by
  classical
  let bad := (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    (z.2.1-z.1.1)/(z.1.2-z.2.2)) '' (S ×ˢ S)
  have hbad : bad.Finite := (hs.prod hs).image _
  obtain ⟨t,ht⟩ : ∃ t : ℝ, t ∉ bad := by
    by_contra! hall
    exact Set.infinite_univ (hbad.subset (show Set.univ ⊆ bad from fun x _ => hall x))
  have hfin : hs.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hs.mem_toFinset.mpr hx⟩
  obtain ⟨O,hOfin,hmin⟩ := Finset.exists_min_image hs.toFinset
    (fun P : ℝ × ℝ => P.1+t*P.2) hfin
  have hO : O ∈ S := hs.mem_toFinset.mp hOfin
  refine ⟨t,O,hO,?_⟩
  intro P hP hnePO
  have hle : O.1+t*O.2 ≤ P.1+t*P.2 := hmin P (hs.mem_toFinset.mpr hP)
  have hlt : O.1+t*O.2 < P.1+t*P.2 := by
    apply lt_of_le_of_ne hle
    intro he
    by_cases hy : O.2 = P.2
    · rw [hy] at he
      exact hnePO (Prod.ext (add_right_cancel he) hy).symm
    · apply ht
      refine ⟨(O,P),⟨hO,hP⟩,?_⟩
      change (P.1-O.1)/(O.2-P.2) = t
      apply (div_eq_iff (sub_ne_zero.mpr hy)).2
      linarith
  linarith
end Q484.Perimeter
