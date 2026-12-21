import JMShiftProjected

namespace Q484.Main
open Finset
open scoped Classical

theorem shift_factor_heavy_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} (j : Fin (n + 1)) (L c : ℕ) (B : Finset G) :
    (univ.filter (fun x : Fin L → Fin (n + 1) → G =>
      c ≤ (univ.filter (fun i => x i j ∈ B)).card)).card * Fintype.card G ^ c ≤
      L.choose c * B.card ^ c * Fintype.card (Fin L → Fin (n + 1) → G) := by
  let f : (Fin (n + 1) → G) →* G :=
    { toFun := fun x => x j
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun _ => y, rfl⟩
  exact projected_shift_heavy_bound f hf L c B

theorem shift_factor_left_heavy_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} (j : Fin (n + 1)) (L c : ℕ) (a : G) (B : Finset G) :
    (univ.filter (fun x : Fin L → Fin (n + 1) → G =>
      c ≤ (univ.filter (fun i => a * x i j ∈ B)).card)).card * Fintype.card G ^ c ≤
      L.choose c * B.card ^ c * Fintype.card (Fin L → Fin (n + 1) → G) := by
  let pull : G ↪ G := (Equiv.mulLeft a⁻¹).toEmbedding
  have hmem (y : G) : y ∈ B.map pull ↔ a * y ∈ B := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change a * (a⁻¹ * z) ∈ B
      simpa using hz
    · intro hy
      refine ⟨a * y, hy, ?_⟩
      change a⁻¹ * (a * y) = y
      simp
  simpa only [hmem, Finset.card_map] using
    shift_factor_heavy_bound j L c (B.map pull)

end Q484.Main
#print axioms Q484.Main.shift_factor_heavy_bound
#print axioms Q484.Main.shift_factor_left_heavy_bound
