import Q484.Spectral.ImageTarget
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical

theorem chamberGather29 {r R : ℕ} [Nonempty (Fin r)] (hR : 0 < R)
    (T : ImageTarget) (hn : T.ordinary) (x : Fin r → T.Y) (y : T.Y)
    (Q : OrdinarySystem (Fin r)) (t : ℝ)
    (price : ∀ (D : Fin r → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost (Fin r) x D V = t * (log (Q.value D V) / log 2) / R) :
    t ≤ (∑ i, T.dist y (x i)) * R := by
  have h := hn.transport (Fin r) (fun _ => y) x
    (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
    (fullDiagonal Set.univ (ZMod 2)) (fullDiagonal_ne_zero _ _)
  rw [hn.collapse _ y _ _ (fullDiagonal_ne_zero _ _), zero_add,
    price _ _ (fullDiagonal_ne_zero _ _), probe_univ_diagonal_value,
    ZMod.card, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at h
  apply (div_le_iff₀ (by exact_mod_cast hR : (0 : ℝ) < R)).mp
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have hc : Fintype.card (i ∈ (Set.univ : Set (Fin r)) → ZMod 2) = 2 := by
    let e : (i ∈ (Set.univ : Set (Fin r)) → ZMod 2) ≃ ZMod 2 :=
      { toFun := fun f => f (Set.mem_univ i)
        invFun := fun a _ => a
        left_inv := fun f => by funext h; rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (ZMod.card 2)
  rw [hc, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one]

#print axioms chamberGather29
end Q484.Spectral
