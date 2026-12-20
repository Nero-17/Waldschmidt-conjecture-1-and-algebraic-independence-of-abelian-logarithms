import Q484.HeightFull.VectorArchPeriods
namespace Q484.HeightFull
open Q484.Height
theorem vectorArchWp (a b : ℂ) (hi : LinearIndependent ℝ ![a,b]) :
    (⟨a,b,hi⟩ : PeriodPair).weierstrassP = FW.wp (vectorArchPeriods a b hi) := by
  classical
  let L : PeriodPair := ⟨a,b,hi⟩
  let f : ℤ × ℤ → L.lattice := fun k =>
    ⟨vectorLatticeMap a b k, L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩⟩
  have inj := vectorLatticeMap_injective a b hi
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => inj (congrArg Subtype.val h),?_⟩
    intro l
    obtain ⟨m,n,h⟩ := L.mem_lattice.mp l.property
    exact ⟨(m,n),Subtype.ext h⟩
  let e := Equiv.ofBijective f bij
  funext z
  change L.weierstrassP z = _
  rw [← L.weierstrassPExcept_add 0,add_comm,FW.wp]
  congr 1
  · simp
  · unfold PeriodPair.weierstrassPExcept
    rw [← e.tsum_eq]
    apply tsum_congr
    intro k
    change (if vectorLatticeMap a b k = 0 then (0 : ℂ) else
      1 / (z - vectorLatticeMap a b k)^2 - 1 / (vectorLatticeMap a b k)^2) = _
    simp only [map_eq_zero_iff _ inj]
    <;> rfl
#print axioms vectorArchWp
end Q484.HeightFull


