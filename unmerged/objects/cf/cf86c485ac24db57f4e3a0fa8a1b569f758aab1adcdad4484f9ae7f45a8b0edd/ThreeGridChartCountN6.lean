import Q484.MixedSlots.ThreeGridChart
namespace Q484.ChartPhysical
open Finset Q484.Mixed Q484.FourierCut Q484.Local
open scoped Classical
theorem threeGridChartCountN6 {N d R : ℕ} [NeZero N] {A ι : Type}
    [Fintype A] [DecidableEq A] [Fintype ι]
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (slot : ι → Fin 2 ↪ Fin d) (budget : Fintype.card ι * R^40 ≤ N^2) :
    let regular := fun x : Fin d → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0
    let good := fun y => regular (residuePoint ((e.trans s).symm y).toAdd)
    ∃ chart : Finset A, chart.card * R^40 ≤ Fintype.card A ∧
      ∀ y, y ∉ chart ↔ good y := by
  intro regular good
  let t := e.trans s
  let bad := fun i => univ.filter (fun y : A => (t.symm y).toAdd (slot i 0) = 0 ∧
      (t.symm y).toAdd (slot i 1) = 0)
  have bound (i : ι) : (bad i).card * N^2 ≤ Fintype.card A := by
    have ne : slot i 0 ≠ slot i 1 := (slot i).injective.ne (by decide)
    let fill : ↥(bad i) × (ZMod N × ZMod N) → A := fun p =>
      t (Multiplicative.ofAdd (Function.update
        (Function.update (t.symm p.1.val).toAdd (slot i 0) p.2.1) (slot i 1) p.2.2))
    have hi : Function.Injective fill := by
      rintro ⟨x,u,v⟩ ⟨y,a,b⟩ h
      have hh : Function.update (Function.update (t.symm x.val).toAdd (slot i 0) u) (slot i 1) v =
          Function.update (Function.update (t.symm y.val).toAdd (slot i 0) a) (slot i 1) b := t.injective h
      refine Prod.ext (Subtype.ext (t.symm.injective ?_)) (Prod.ext ?_ ?_)
      · change (t.symm x.val).toAdd = (t.symm y.val).toAdd
        funext k
        by_cases h0 : k = slot i 0
        · subst k
          exact (mem_filter.mp x.property).2.1.trans (mem_filter.mp y.property).2.1.symm
        by_cases h1 : k = slot i 1
        · subst k
          exact (mem_filter.mp x.property).2.2.trans (mem_filter.mp y.property).2.2.symm
        simpa [h0,h1] using congrFun hh k
      · simpa [ne] using congrFun hh (slot i 0)
      · simpa using congrFun hh (slot i 1)
    simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card, pow_two] using
      Fintype.card_le_of_injective fill hi
  refine ⟨univ.biUnion bad, ?_, ?_⟩
  · have hb : (univ.biUnion bad).card * N^2 ≤ Fintype.card ι * Fintype.card A := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      simpa using sum_le_sum (s := univ) (fun i _ => bound i)
    have h := (Nat.mul_le_mul_left (univ.biUnion bad).card budget).trans hb
    rw [← mul_assoc, mul_comm _ (Fintype.card ι), mul_assoc] at h
    by_cases hi : Nonempty ι
    · exact Nat.le_of_mul_le_mul_left h (Fintype.card_pos_iff.mpr hi)
    · letI : IsEmpty ι := not_nonempty_iff.mp hi
      simp
  · intro y
    simp only [good,regular,residuePoint,ZMod.natCast_zmod_val,bad,t,mem_biUnion,mem_univ,true_and,mem_filter,not_exists,not_and_or]
#print axioms threeGridChartCountN6
end Q484.ChartPhysical

