import Q484.HeightFull.LongDivision
import Q484.HeightFull.OrbitShiftBall
namespace Q484.HeightDisk
open Q484.Height Finset
open scoped Classical
variable {K G : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [AddCommGroup G] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (φ : parameterDisk p K ≃+ H) (N : ℕ) (cop : ¬ p ∣ N)
include φ cop

theorem longDiskFree : ∀ z ∈ H, N • z = 0 → z = 0 := by
  intro z hz he
  have n : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => cop (by rw [h]; exact dvd_zero _))
  let a : H := ⟨z,hz⟩
  have ea : N • a = 0 := Subtype.ext he
  have eb : N • φ.symm a = 0 := by rw [← map_nsmul,ea,map_zero]
  have eb' : N • (φ.symm a).val = 0 := congrArg Subtype.val eb
  rw [nsmul_eq_mul] at eb'
  have eq : φ.symm a = 0 := Subtype.ext ((mul_eq_zero.mp eb').resolve_left n)
  exact congrArg Subtype.val (φ.symm.injective (eq.trans (map_zero _).symm))

theorem longDiskPoles (base : G) (D : Finset G) :
    ∃ poles : Finset G, poles.card ≤ D.card ∧
      ∀ z : G, N • z = N • base → (∃ c ∈ D, z - c ∈ H) → z ∈ poles :=
  by
    letI : NeZero N := ⟨fun h => cop (by rw [h]; exact dvd_zero _)⟩
    exact torsion_ball_poles H (longDiskFree p H φ N cop) base D

theorem longDiskHit (P : G) {A : Type} (f : A → G) (inj : Function.Injective f)
    (tors : ∀ a, N • f a = 0) : Set.Subsingleton {a | P + f a ∈ H} := by
  intro a ha b hb
  apply inj
  apply sub_eq_zero.mp
  apply longDiskFree p H φ N cop
  · simpa using H.sub_mem (show P + f a ∈ H from ha) (show P + f b ∈ H from hb)
  · rw [smul_sub,tors,tors,sub_zero]

theorem longDiskHitCard (P : G) {A : Type} (f : A → G) (inj : Function.Injective f)
    (tors : ∀ a, N • f a = 0) (s : Finset A) :
    (s.filter fun a => P + f a ∈ H).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact longDiskHit p H φ N cop P f inj tors (mem_filter.mp ha).2 (mem_filter.mp hb).2

#print axioms longDiskFree
#print axioms longDiskPoles
#print axioms longDiskHitCard
end Q484.HeightDisk

