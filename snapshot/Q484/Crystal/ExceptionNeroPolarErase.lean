import Q484.Crystal.ExceptionNeroPairErase
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
open Finset

theorem exceptionNeroPolarErase {K J : Type} [Field K] [Fintype J] [DecidableEq J]
    (β : J → Fin 2) (i j : J) (hij : i ≠ j)
    (p : {k : J // k ≠ i ∧ k ≠ j} → Fin 2) :
    ∃ c : K, neroPairDiff (fun u (g : NeroSL K) => ∏ l, g.val (u l) (β l)) i j p =
      c • (fun g : NeroSL K => ∏ l : {k : J // k ≠ i ∧ k ≠ j}, g.val (p l) (β l.val)) := by
  have minor (a b : Fin 2) :
      ∃ c : K, ∀ g : NeroSL K, g.val 0 a * g.val 1 b - g.val 1 a * g.val 0 b = c := by
    fin_cases a <;> fin_cases b
    · exact ⟨0, fun g => by ring⟩
    · refine ⟨1, fun g => ?_⟩
      have h := g.property
      rw [Matrix.det_fin_two] at h
      exact (by ring : g.val 0 0 * g.val 1 1 - g.val 1 0 * g.val 0 1 =
        g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0).trans h
    · refine ⟨-1, fun g => ?_⟩
      have h := g.property
      rw [Matrix.det_fin_two] at h
      exact (by ring : g.val 0 1 * g.val 1 0 - g.val 1 1 * g.val 0 0 =
        -(g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0)).trans (congrArg Neg.neg h)
    · exact ⟨0, fun g => by ring⟩
  obtain ⟨c,hc⟩ := minor (β i) (β j)
  refine ⟨c, ?_⟩
  funext g
  have split (a b : Fin 2) :
      (∏ l, g.val (neroPairFill i j a b p l) (β l)) =
        g.val a (β i) * g.val b (β j) *
          ∏ l : {k : J // k ≠ i ∧ k ≠ j}, g.val (p l) (β l.val) := by
    let f := fun l => g.val (neroPairFill i j a b p l) (β l)
    have rest : (∏ l : {k : J // k ≠ i ∧ k ≠ j}, g.val (p l) (β l.val)) =
        ∏ l ∈ (univ.erase i).erase j, f l := by
      refine prod_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
      · intro l _
        exact mem_erase.mpr ⟨l.property.2,mem_erase.mpr ⟨l.property.1,mem_univ _⟩⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro l hl
        exact ⟨⟨l, (mem_erase.mp (mem_erase.mp hl).2).1, (mem_erase.mp hl).1⟩, mem_univ _, rfl⟩
      · intro l _
        simp [f, neroPairFill, l.property.1, l.property.2]
    have hj : j ∈ (univ : Finset J).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [rest, mul_assoc]
    change (∏ l, f l) = _
    rw [← mul_prod_erase univ f (mem_univ i), ← mul_prod_erase (univ.erase i) f hj]
    simp [f, neroPairFill, hij.symm]
  simp only [neroPairDiff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, split, ← sub_mul, hc]

end Q484.Crystal
