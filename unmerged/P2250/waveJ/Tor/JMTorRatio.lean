import JLTorKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pi.Basic

namespace Q484.Local

theorem fw_preimage_ratio {H G : Type*} [Group H] [Group G]
    [Fintype H] [Fintype G] (f : H →* G) (hf : Function.Surjective f)
    {k N C : ℕ} (B : Set (Fin k → G))
    (h : B.ncard * N ^ 2 ≤ C * Fintype.card G ^ k) :
    ((fun x : Fin k → H => fun i => f (x i)) ⁻¹' B).ncard * N ^ 2 ≤
      C * Fintype.card H ^ k := by
  classical
  let F : (Fin k → H) →* (Fin k → G) :=
    { toFun := fun x i => f (x i)
      map_one' := funext fun _ => map_one f
      map_mul' := fun x y => funext fun i => map_mul f (x i) (y i) }
  have hs : Function.Surjective F := by
    intro y
    exact ⟨fun i => Classical.choose (hf (y i)),
      funext fun i => Classical.choose_spec (hf (y i))⟩
  have total := fw_preimage_ncard_of_surjective F hs Set.univ
  rw [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin] at total
  change (F ⁻¹' B).ncard * N ^ 2 ≤ C * Fintype.card H ^ k
  rw [fw_preimage_ncard_of_surjective F hs B, total,
    Nat.mul_right_comm B.ncard, ← Nat.mul_assoc C]
  exact Nat.mul_le_mul_right _ h

end Q484.Local
