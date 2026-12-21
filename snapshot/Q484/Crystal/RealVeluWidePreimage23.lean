import Q484.Crystal.RealVeluWideSpan23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal Q484.JointCrystal Q484.MixedSlots

theorem firstDeuringRealVeluWidePreimage23 {D G : Type} [AddCommGroup D]
    [AddCommGroup G] (exp : ℂ →+ G) (ι : D →+ G) (H : AddSubgroup D)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val) :
    (H.map ι).comap exp = AddSubgroup.closure ((exp.ker : Set ℂ) ∪ Set.range r) := by
  apply le_antisymm
  · intro z hz
    change exp z ∈ H.map ι at hz
    obtain ⟨x,hx,hz⟩ := hz
    let h : H := ⟨x,hx⟩
    have diff : z - r h ∈ exp.ker := by
      change exp (z - r h) = 0
      rw [map_sub,hr]
      exact sub_eq_zero.mpr hz.symm
    let C := AddSubgroup.closure ((exp.ker : Set ℂ) ∪ Set.range r)
    have hd : z - r h ∈ C := AddSubgroup.subset_closure (Or.inl diff)
    have hm : r h ∈ C := AddSubgroup.subset_closure (Or.inr ⟨h,rfl⟩)
    exact (sub_add_cancel z (r h)) ▸ C.add_mem hd hm
  · apply (AddSubgroup.closure_le _).mpr
    rintro z (hz | ⟨h,rfl⟩)
    · change exp z = 0 at hz
      change exp z ∈ H.map ι
      rw [hz]
      exact (H.map ι).zero_mem
    · change exp (r h) ∈ H.map ι
      exact ⟨h.val,h.property,(hr h).symm⟩

theorem firstDeuringRealVeluWideRange23 {K L D : Type} [Field K] [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [AddCommGroup D]
    {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (s i : Fin 3) {G : Type} [AddCommGroup G]
    (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ (threeShiftPair d hi s).lattice)
    (ι : D →+ G) (H : AddSubgroup D)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (target : Set.range (d i).Λ = ((H.map ι).comap exp : Set ℂ)) :
    Set.range (d i).Λ = (AddSubgroup.closure
      (Set.range (d s).Λ ∪ Set.range r) : Set ℂ) := by
  have old : (exp.ker : Set ℂ) = Set.range (d s).Λ := by
    rw [threeShiftPeriods_range d hi s]
    exact Set.ext fun z => ker z
  rw [target, firstDeuringRealVeluWidePreimage23 exp ι H r hr, old]

#print axioms firstDeuringRealVeluWidePreimage23
#print axioms firstDeuringRealVeluWideRange23
end Q484.Crystal.NeroFirstCopy
