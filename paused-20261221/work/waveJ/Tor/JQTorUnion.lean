import JPTorCount
namespace Q484.Local
open scoped Classical
theorem fwFiniteBad_ratio {X Idx : Type*} [Fintype X] [Fintype Idx]
    (B : Idx → X → Prop) (C : Idx → ℕ) (N : ℕ)
    (h : ∀ j, (Finset.univ.filter (B j)).card * N ^ 2 ≤ C j * Fintype.card X) :
    (Finset.univ.filter (fun x => ∃ j, B j x)).card * N ^ 2 ≤
      (∑ j, C j) * Fintype.card X := by
  classical
  have he : (Finset.univ.filter (fun x => ∃ j, B j x)) =
      Finset.univ.biUnion (fun j => Finset.univ.filter (B j)) := by
    ext x
    simp
  rw [he]
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => h j
theorem fwMarkedUnion_ratio {Row Grid Idx : Type} [Fintype Row] [Fintype Grid] [Fintype Idx]
    {n k draws N : ℕ} (v : Row ≃ (Fin (n+1) → Grid))
    (e : Idx → (Fin k ↪ Fin draws)) (i : Idx → Fin (n+1))
    (P : Idx → (Fin k → Grid) → Prop) (C : Idx → ℕ)
    (hc : ∀ j, (Finset.univ.filter (P j)).card * N ^ 2 ≤ C j * Fintype.card Grid ^ k) :
    (Finset.univ.filter (fun x : Fin draws → Row => ∃ j, P j (fun a => v (x (e j a)) (i j)))).card * N ^ 2 ≤
      (∑ j, C j) * Fintype.card (Fin draws → Row) :=
  fwFiniteBad_ratio (fun j (x : Fin draws → Row) => P j (fun a => v (x (e j a)) (i j))) C N
    (fun j => fwMarkedSample_ratio v (e j) (i j) (P j) (hc j))
theorem fwFiniteBad_avoid {X Idx : Type*} [Fintype X] [Nonempty X] [Fintype Idx]
    (B : Idx → X → Prop) (C : Idx → ℕ) (N : ℕ)
    (h : ∀ j, (Finset.univ.filter (B j)).card * N ^ 2 ≤ C j * Fintype.card X)
    (budget : (∑ j, C j) < N ^ 2) : ∃ x, ∀ j, ¬ B j x := by
  classical
  by_contra! hall
  have he : (Finset.univ.filter (fun x => ∃ j, B j x)) = Finset.univ := by
    ext x
    simp [hall x]
  have hle := fwFiniteBad_ratio B C N h
  rw [he, Finset.card_univ, Nat.mul_comm (Fintype.card X)] at hle
  exact (Nat.not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_right budget Fintype.card_pos)
end Q484.Local
