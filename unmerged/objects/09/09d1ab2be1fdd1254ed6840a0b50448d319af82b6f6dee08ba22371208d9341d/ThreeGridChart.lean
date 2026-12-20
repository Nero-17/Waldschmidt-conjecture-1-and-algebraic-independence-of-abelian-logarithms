import Q484.MixedSlots.ThreeGridBox
namespace Q484.ChartPhysical
open Finset
open scoped Classical
variable {N d R : ℕ} [NeZero N] {A : Type} [Fintype A] [DecidableEq A]

theorem threeGridChart (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (j : Fin 3 → Fin d) (budget : 3 * R^40 ≤ N) :
    ∃ chart : Finset A, chart.card * R^40 ≤ Fintype.card A ∧
      ∀ y ∉ chart, ∀ i, (t.symm y).toAdd (j i) ≠ 0 := by
  let bad := fun i => univ.filter (fun y : A => (t.symm y).toAdd (j i) = 0)
  have bound (i : Fin 3) : (bad i).card * N ≤ Fintype.card A := by
    let fill : ↥(bad i) × ZMod N → A := fun p =>
      t (Multiplicative.ofAdd (Function.update (t.symm p.1.val).toAdd (j i) p.2))
    have hi : Function.Injective fill := by
      rintro ⟨x,u⟩ ⟨y,v⟩ h
      have hh : Function.update (t.symm x.val).toAdd (j i) u =
          Function.update (t.symm y.val).toAdd (j i) v := t.injective h
      refine Prod.ext (Subtype.ext (t.symm.injective ?_)) ?_
      · change (t.symm x.val).toAdd = (t.symm y.val).toAdd
        funext k
        by_cases hk : k = j i
        · subst k
          exact (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm
        · simpa [hk] using congrFun hh k
      · simpa using congrFun hh (j i)
    simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
      Fintype.card_le_of_injective fill hi
  refine ⟨univ.biUnion bad, ?_, ?_⟩
  · have hb : (univ.biUnion bad).card * N ≤ 3 * Fintype.card A := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      simpa using sum_le_sum (s := univ) (fun i _ => bound i)
    have h := (Nat.mul_le_mul_left (univ.biUnion bad).card budget).trans hb
    rw [← mul_assoc, mul_comm _ 3, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  · intro y hy i hz
    exact hy (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
#print axioms threeGridChart
end Q484.ChartPhysical
