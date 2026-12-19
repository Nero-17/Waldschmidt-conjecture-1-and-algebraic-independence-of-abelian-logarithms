import Q484.Crystal.RealVeluWideExp23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal Q484.JointCrystal Q484.MixedSlots

theorem firstDeuringRealVeluWideSpan23 {K L D : Type} [Field K] [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [AddCommGroup D]
    {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (s i : Fin 3) {G : Type} [AddCommGroup G]
    (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ (threeShiftPair d hi s).lattice)
    (ι : D →+ G) (H : AddSubgroup D)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (gen : Set.range (d i).Λ = (AddSubgroup.closure
      (Set.range (d s).Λ ∪ Set.range r) : Set ℂ)) :
    (∀ z, (d i).exp z = 0 ↔ z ∈ (threeShiftPair d hi i).lattice) ∧
    (∀ z, exp z ∈ H.map ι ↔ z ∈ (threeShiftPair d hi i).lattice) := by
  have old (p : ℤ × ℤ) : (d s).Λ p ∈ Set.range (d i).Λ := by
    rw [gen]
    exact AddSubgroup.subset_closure (Or.inl ⟨p,rfl⟩)
  obtain ⟨a,ha⟩ := old (1,0)
  obtain ⟨b,hb⟩ := old (0,1)
  have lifts (h : H) : ∃ p : ℤ × ℤ, exp ((d i).Λ p) = ι h.val := by
    have mem : r h ∈ Set.range (d i).Λ := by
      rw [gen]
      exact AddSubgroup.subset_closure (Or.inr ⟨h,rfl⟩)
    obtain ⟨p,hp⟩ := mem
    exact ⟨p,(congrArg exp hp).trans (hr h)⟩
  have sub : AddSubgroup.closure (Set.range (d s).Λ ∪ Set.range r) ≤
      (H.map ι).comap exp := by
    apply (AddSubgroup.closure_le _).mpr
    rintro z (⟨p,rfl⟩ | ⟨h,rfl⟩)
    · have mem : (d s).Λ p ∈ ((threeShiftPair d hi s).lattice : Set ℂ) := by
        rw [← threeShiftPeriods_range d hi s]
        exact ⟨p,rfl⟩
      change exp ((d s).Λ p) ∈ H.map ι
      rw [(ker _).mpr mem]
      exact (H.map ι).zero_mem
    · change exp (r h) ∈ H.map ι
      exact ⟨h.val,h.property,(hr h).symm⟩
  have image (p : ℤ × ℤ) : exp ((d i).Λ p) ∈ H.map ι := by
    have mem : (d i).Λ p ∈ Set.range (d i).Λ := ⟨p,rfl⟩
    rw [gen] at mem
    exact sub mem
  exact firstDeuringRealVeluWideExp23 d hi s i exp ker ι H a b ha hb lifts
    (image (1,0)) (image (0,1))

#print axioms firstDeuringRealVeluWideSpan23
end Q484.Crystal.NeroFirstCopy
