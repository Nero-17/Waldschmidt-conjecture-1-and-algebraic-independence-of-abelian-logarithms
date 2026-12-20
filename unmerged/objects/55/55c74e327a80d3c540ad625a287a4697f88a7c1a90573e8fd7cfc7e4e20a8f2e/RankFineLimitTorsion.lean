import Q484.HeightFull.RankFineOpen
namespace Q484.Height
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {I G X : Type*} [AddCommGroup G] [AddCommGroup X]

theorem rankFineLogTorsion (H : AddSubgroup X) (localLog : X →+ ℚ_[p])
    (chart : Set.InjOn localLog H) {x : X} (hx : localLog x = 0) :
    H.index • x = 0 :=
  chart (H.nsmul_index_mem x) H.zero_mem (by rw [map_nsmul, hx, smul_zero, map_zero])

theorem rankFineLogNonzero (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint)
    (P : I → G) (free : LinearIndependent ℤ P) :
    ∀ i, localLog (actualPoint (P i)) ≠ 0 := by
  classical
  intro i hi
  have h : H.index • P i = 0 := inj (by
    rw [map_nsmul, map_zero]
    exact rankFineLogTorsion H localLog chart hi)
  have hz : ∑ j ∈ ({i} : Finset I), (H.index : ℤ) • P j = 0 := by simpa using h
  exact finite (Int.ofNat_eq_zero.mp (linearIndependent_iff'.mp free {i}
    (fun _ => (H.index : ℤ)) hz i (by simp)))

end Q484.Height
#print axioms Q484.Height.rankFineLogNonzero
