import Q484.HeightFull.RankArchTorusLocalJoint
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk
variable {I B K G C : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup C]
  [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
  {N : ℕ} [NeZero N]

theorem rankStopTowerProj (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (P : B →+ C) (inj : Function.Injective P)
    (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (π : I → G →+ B)
    (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (small : ∀ i, π i R ∈ D.comap P) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let H := D.comap P
    let proj := fun i => (rankArchTorusRow (π i) H).comp U.subtype
    let lab := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
    let inc := QuotientAddGroup.mk' H
    ∃ (r q : U), r.val = R ∧ q.val = n • Q ∧ N • q = n • r ∧
      (∀ a i, proj i (lab.symm a).val = inc (β.symm (a.1 i)).val) ∧
      Function.Injective (fun z : killedBy N B => inc z.val) ∧
      (∀ i, proj i r = 0) ∧
      (∀ x, (orbitMarkedPoint q lab x).val = orbitMarkedPoint (n • Q) basis x) ∧
      ∃ rr : I → ZMod N × ZMod N, ∀ i, proj i q = inc (β.symm (rr i)).val := by
  intro U H proj lab inc
  have hu : Q ∈ U := (show AddSubgroup.zmultiples Q ≤ U from le_sup_left)
    (AddSubgroup.mem_zmultiples Q)
  have hr : R ∈ U := by rw [← hQ]; exact U.nsmul_mem hu N
  have eq : N • (n • Q) = n • R := by rw [smul_comm,hQ]
  have div := rankArchDiskDivision P inj param hpN β size π R (n • Q) n eq small
  have d : ∀ i, ∃ a ∈ H, N • a = π i (n • R) := by
    intro i
    rw [map_nsmul]
    exact div i
  obtain ⟨rr,hrr⟩ := rankArchTorusRow_division β π H (n • R) (n • Q) eq d
  refine ⟨⟨R,hr⟩,⟨n • Q,U.nsmul_mem hu n⟩,rfl,rfl,Subtype.ext eq,?_,
    rankArchTorusRow_inj H (rankArchDiskPreimage_free P inj param (NeZero.ne N)),
    ?_,fun _ => rfl,rr,hrr⟩
  · exact fun a i => congrArg inc (ht a i)
  · exact fun i => (rankArchTorusRow_zero (π i) H R).mpr (small i)

#print axioms rankStopTowerProj
end Q484.HeightGrid

