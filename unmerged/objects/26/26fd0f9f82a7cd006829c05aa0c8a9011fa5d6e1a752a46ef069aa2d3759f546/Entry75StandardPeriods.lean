import Q484.HeightFull.VectorArchPeriods
namespace Q484.JointCrystal
open Q484.HeightFull

theorem entry75StandardPeriods (a b : ℂ) (hi : LinearIndependent ℝ ![a,b])
    (orient : 0 < (a/b).im) :
    ∃ (Λ : ℤ × ℤ →+ ℂ) (pp : PeriodPair),
      Function.Injective Λ ∧ Set.range Λ = (pp.lattice : Set ℂ) ∧
      0 < (Λ (1,0) / Λ (0,1)).im ∧ Λ (1,0) = a ∧ Λ (0,1) = b ∧
      pp.ω₁ = a ∧ pp.ω₂ = b ∧ ∀ k, Λ k = k.1*a+k.2*b := by
  let pp : PeriodPair := ⟨a,b,hi⟩
  have ha : vectorLatticeMap a b (1,0) = a := by simp [vectorLatticeMap]
  have hb : vectorLatticeMap a b (0,1) = b := by simp [vectorLatticeMap]
  refine ⟨vectorLatticeMap a b,pp,vectorLatticeMap_injective a b hi,?_,
    by rwa [ha,hb],ha,hb,rfl,rfl,fun _ => rfl⟩
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact pp.mem_lattice.mpr ⟨k.1,k.2,rfl⟩
  · intro h
    obtain ⟨m,n,he⟩ := pp.mem_lattice.mp h
    exact ⟨(m,n),he⟩

#print axioms entry75StandardPeriods
end Q484.JointCrystal
