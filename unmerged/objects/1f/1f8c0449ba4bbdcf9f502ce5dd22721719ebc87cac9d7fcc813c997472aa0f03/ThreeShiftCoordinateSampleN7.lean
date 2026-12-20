import Q484.MixedSlots.ThreeShiftConsecutiveN6

namespace Q484.MixedSlots
open Finset
open scoped Classical

theorem threeShiftCoordinateOrderN7 {G : Type} [AddCommGroup G] {N : ℕ}
    (f : G →+ ZMod N) (x : G) (hx : f x = 1) (hn : N • x = 0) :
    addOrderOf x = N := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn) ?_
  have h := congrArg f (addOrderOf_nsmul_eq_zero x)
  rw [map_nsmul,hx,map_zero,nsmul_eq_mul,mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

theorem threeShiftCoordinateSampleN7 {B : Type} [Nonempty B] {d N p : ℕ}
    (slot : B → Fin 2 → Fin d) (hp : 0 < p) (hN : p^2 ≤ N)
    (base : Fin d → ZMod N) :
    ∃ sample : Finset (Fin d → ZMod N),
      sample = (range (p^2)).image (fun j => base + j • (1 : Fin d → ZMod N)) ∧
      sample.Nonempty ∧ sample.card = p^2 ∧
      ∀ b (x : Fin d → ZMod N), Set.InjOn (fun z => fun i => (x+z) (slot b i))
        (sample : Set (Fin d → ZMod N)) := by
  let π : B → (Fin d → ZMod N) →+ (Fin 2 → ZMod N) :=
    fun b => { toFun := fun y i => y (slot b i)
               map_zero' := rfl
               map_add' := fun _ _ => rfl }
  suffices order : ∀ b, addOrderOf (π b 1) = N by
    obtain ⟨s,hs,hne,hc,hi⟩ := threeShiftConsecutiveN6 (E := fun _ : B => Fin 2 → ZMod N) π 1 hp hN order base
    refine ⟨s,?_,hne,hc,hi⟩
    rw [hs]
    ext y
    simp only [Finset.mem_image]
  intro b
  let f : (Fin 2 → ZMod N) →+ ZMod N :=
    { toFun := fun y => y 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine threeShiftCoordinateOrderN7 f _ rfl ?_
  funext i
  change N • (1 : ZMod N) = 0
  rw [nsmul_eq_mul,mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)

#print axioms threeShiftCoordinateSampleN7
end Q484.MixedSlots

