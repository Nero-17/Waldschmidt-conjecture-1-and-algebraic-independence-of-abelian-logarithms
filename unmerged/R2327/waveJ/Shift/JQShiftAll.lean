import JQShiftFour
import JPShiftMarked
import JMShiftActualCollision
import JPShiftFullKernel
import JPShiftGeomCast
namespace Q484.Main
open Finset

/-- Line 920. All four types of tests are evaluated on the same marked
row sample. Only the incidence count and single-draw row bounds enter. -/
theorem marked_block_simultaneous
    {Row Grid Inc F I : Type} [Fintype Row] [Fintype Grid] [Fintype Inc]
    [Fintype F] [Fintype I] [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid]
    {n : ℕ} (v : Row ≃ (Fin (n+1) → Grid)) (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L c d M P N g C : ℕ) (hg : 0 < g) (size : Fintype.card Grid = N^(2*g))
    (bad : Inc → Finset (Fin L → Row))
    (inc : (∑ t, (bad t).card) * N^2 ≤
      (n+1) * L.choose (g+1) * C * Fintype.card (Fin L → Row))
    (B : F → Finset Grid) (D : I → Finset Grid)
    (hb : ∀ t, (B t).card ≤ M) (hd : ∀ t, (D t).card ≤ P)
    (geom : (((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ)^2)
    (hf : (Fintype.card F : ℝ) * (L : ℝ)^c * ((M : ℝ) / Fintype.card Grid)^c < 1 / 3)
    (hi : (Fintype.card I : ℝ) * (L : ℝ)^d * ((P : ℝ) / Fintype.card Grid)^d < 1 / 3) :
    ∃ x : Fin L → Row, (∀ t, x ∉ bad t) ∧ Function.Injective x ∧
      (∀ t, (univ.filter (fun k => v (x k) (i t) ∈ B t)).card < c) ∧
      (∀ t, (univ.filter (fun k => v (x k) (j t) ∈ D t)).card < d) := by
  classical
  have hsize := (Fintype.card_congr v).trans (shift_full_kernel_card n N g size)
  have coll := shift_actual_collision_sum L N (g*(n+1)) (Nat.mul_pos hg (Nat.succ_pos n)) hsize
  let repeatBad := shiftCollisionEvent (fun x : Fin L → Row => x)
  let left := fun t : F => univ.filter (fun x : Fin L → Row =>
    c ≤ (univ.filter (fun k => v (x k) (i t) ∈ B t)).card)
  let right := fun t : I => univ.filter (fun x : Fin L → Row =>
    d ≤ (univ.filter (fun k => v (x k) (j t) ∈ D t)).card)
  have pairs := Nat.add_le_add inc coll
  rw [← Nat.add_mul, ← Nat.add_mul] at pairs
  obtain ⟨x, hx, hr, hl, hu, _⟩ := shift_four_same_sample bad repeatBad left right
    N ((n+1) * L.choose (g+1) * C + L^2) pairs
    (shift_geom_cast (n+1) C L g (L^2) N le_rfl geom)
    (shift_marked_rows v i L c M B hb hf) (shift_marked_rows v j L d P D hd hi)
    (fun _ (_ : Unit) => True) (by intros; trivial)
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro a b he
    by_contra hne
    exact hr ⟨(a,b), hne⟩ (mem_filter.mpr ⟨mem_univ _, he⟩)
  · intro t
    exact lt_of_not_ge (fun h => hl t (mem_filter.mpr ⟨mem_univ _, h⟩))
  · intro t
    exact lt_of_not_ge (fun h => hu t (mem_filter.mpr ⟨mem_univ _, h⟩))
end Q484.Main
#print axioms Q484.Main.marked_block_simultaneous
