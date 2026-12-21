import JSTorInc
import JSTorRates
import JQShiftAll
namespace Q484.Local
open Finset
open scoped Classical

theorem fwMarkedSample_actual
    {Row Grid F I : Type} [Fintype Row] [Fintype Grid] [Fintype F] [Fintype I]
    [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid]
    {n : ℕ} (v : Row ≃ (Fin (n+1) → Grid)) (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L c d M N g C : ℕ) (hg : 0 < g) (size : Fintype.card Grid = N^(2*g))
    (P : (Fin (g+1) → Grid) → Prop)
    (hc : (univ.filter P).card * N^2 ≤ C * Fintype.card Grid ^ (g+1))
    (B : F → Finset Grid) (D : I → Finset Grid)
    (hb : ∀ t, (B t).card ≤ M) (r : ℝ) (hr : 0 ≤ r)
    (hd : ∀ t, ((D t).card : ℝ) ≤ r * Fintype.card Grid)
    (geom : (((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ)^2)
    (hf : (Fintype.card F : ℝ) * (L : ℝ)^c * ((M : ℝ) / Fintype.card Grid)^c < 1 / 3)
    (hi : (Fintype.card I : ℝ) * (L : ℝ)^d * r^d < 1 / 3) :
    ∃ x : Fin L → Row, (∀ t : fwIndex n g L, x ∉ fwIncEvent v P t) ∧ Function.Injective x ∧
      (∀ t, (univ.filter (fun k => v (x k) (i t) ∈ B t)).card < c) ∧
      (∀ t, (univ.filter (fun k => v (x k) (j t) ∈ D t)).card < d) := by
  obtain ⟨hp, _, hratio⟩ := fwProjectedFloorBudget D r hr hd
  refine Q484.Main.marked_block_simultaneous v i j L c d M
    ⌊r * (Fintype.card Grid : ℝ)⌋₊ N g C hg size (fwIncEvent v P)
    (fwMarkedSample_sum_ratio v P hc) B D hb hp geom hf ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hratio d) (by positivity)) hi
end Q484.Local
