import Q484.HeightFull.VectorArchPeriods
namespace Q484.Height.FW
open Q484.HeightFull
set_option Elab.async false

theorem chainSigmaHalf (p : PeriodPair) (ω : ℂ) (h : 2*ω = p.ω₁ ∨ 2*ω = p.ω₂) :
    ω ∉ p.lattice ∧ 2*ω ∈ p.lattice := by
  obtain ⟨a,b,hi⟩ := p
  change 2*ω = a ∨ 2*ω = b at h
  let f := vectorLatticeMap a b
  have inj : Function.Injective f := vectorLatticeMap_injective a b hi
  have ex : ∃ k : ℤ × ℤ, f k = 2*ω ∧ (k.1 = 1 ∨ k.2 = 1) := by
    rcases h with ha | hb
    · exact ⟨(1,0),by simp [f,vectorLatticeMap,ha],Or.inl rfl⟩
    · exact ⟨(0,1),by simp [f,vectorLatticeMap,hb],Or.inr rfl⟩
  obtain ⟨k,hk,odd⟩ := ex
  refine ⟨?_, PeriodPair.mem_lattice.mpr ⟨k.1,k.2,hk⟩⟩
  intro hw
  obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp hw
  change f (m,n) = ω at he
  have eq : (m,n) + (m,n) = k := inj (by rw [map_add,he,hk,two_mul])
  subst k
  change m+m = 1 ∨ n+n = 1 at odd
  omega
#print axioms chainSigmaHalf
end Q484.Height.FW
