import Q484.SignedFull.UnifiedPerfect
namespace Q484.Signed

variable {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (down : ∀ n, V (n+1) →+ V n)

def unifiedInverseLimit : AddSubgroup (∀ n, V n) where
  carrier := {v | ∀ n, down n (v (n+1)) = v n}
  zero_mem' := by intro n; exact map_zero (down n)
  add_mem' := by
    intro v w hv hw n
    change down n (v (n+1) + w (n+1)) = v n + w n
    rw [map_add,hv n,hw n]
  neg_mem' := by
    intro v hv n
    change down n (-v (n+1)) = -v n
    rw [map_neg,hv n]

def unifiedProjection (n : ℕ) : unifiedInverseLimit down →+ V n where
  toFun v := v.val n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem unified_inverse_perfect {p : ℕ} [Fact p.Prime]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t w, f (n+1) t (up n (n+1) (Nat.le_succ n) w) =
      ↑(p * (f n (down n t) w).val))
    (finiteDuality : ∀ n, Function.Bijective (kummerCirclePair p n (f n))) :
    Function.Bijective (selmerSignedPairing p up down (unifiedProjection down) f adj
      (fun n j => j.property n)).choose := by
  have he := (selmerSignedPairing p up down (unifiedProjection down) f adj
    (fun n j => j.property n)).choose_spec
  constructor
  · intro a b h
    apply Subtype.ext
    funext n
    apply (finiteDuality n).1
    apply AddMonoidHom.ext
    intro w
    have eq := DFunLike.congr_fun h (tateInc up n w)
    rw [he,he] at eq
    exact eq
  · exact unified_tate_surjective up down (unifiedProjection down) f adj
      (fun n j => j.property n) finiteDuality (fun v hv => ⟨⟨v,hv⟩,fun _ => rfl⟩)

#print axioms unified_inverse_perfect
end Q484.Signed
