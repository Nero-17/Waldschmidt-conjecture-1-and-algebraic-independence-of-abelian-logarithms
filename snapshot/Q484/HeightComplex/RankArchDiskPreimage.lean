import Q484.HeightComplex.RankArchDiskParameter

namespace Q484.Height
open Q484.HeightDisk
variable {G B C : Type*} [AddCommGroup G] [AddCommGroup B] [AddCommGroup C]
    {K : Type} [NormedField K] [IsUltrametricDist K] {p N : ℕ}
    {π : G →+ B} {H : AddSubgroup C} {g : G}

theorem rankArchDiskPreimage_free [CharZero K] (P : B →+ C) (inj : Function.Injective P)
    (e : parameterDisk p K ≃+ H) (hn : N ≠ 0) :
    ∀ b ∈ H.comap P, N • b = 0 → b = 0 := by
  intro b hb he
  let c : H := ⟨P b,hb⟩
  have hc : N • c = 0 := by
    apply Subtype.ext
    change N • P b = 0
    rw [← map_nsmul,he,map_zero]
  have ht : N • e.symm c = 0 := by rw [← map_nsmul,hc,map_zero]
  have hu : e.symm c = 0 := by
    apply Subtype.ext
    have hz : N • (e.symm c).val = 0 := congrArg Subtype.val ht
    rw [nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hzero : c = 0 := e.symm.injective (hu.trans (map_zero _).symm)
  apply inj
  rw [map_zero]
  exact congrArg Subtype.val hzero

theorem rankArchDiskPreimage_split [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (P : B →+ C) (e : parameterDisk p K ≃+ H) (cop : ¬ p ∣ N)
    (hg : g ∈ rankArchDiskSubgroup π (H.comap P) N) :
    ∃ a : C, ∃ u : parameterDisk p K, N • a = 0 ∧ P (π g) = a + (e u).val ∧
      (π g ∉ H.comap P → a ≠ 0) := by
  have mem : g ∈ rankArchDiskSubgroup (P.comp π) H N := by
    rw [rankArchDisk_mem,AddMonoidHom.comp_apply,← map_nsmul]
    exact rankArchDisk_mem.mp hg
  exact rankArchDisk_split_coprime e cop mem

#print axioms rankArchDiskPreimage_free
#print axioms rankArchDiskPreimage_split
end Q484.Height

