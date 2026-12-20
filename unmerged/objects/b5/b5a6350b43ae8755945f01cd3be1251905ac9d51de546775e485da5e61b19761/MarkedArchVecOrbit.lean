import Q484.HeightFull.MarkedArchVecGrid
namespace Q484.HeightFull
open Q484.Height Q484.Height.ComplexFactor Q484.Crystal Q484.Mixed Q484.Height.MarkedProjection
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {I : Type} [LinearOrder I] {N n : ℕ} [NeZero N]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Grid" => Multiplicative (Fin n → ZMod N)

theorem markedArchVecOrbit (expV : ℂ × ℂ →+ G) (u : ℂ →+ H)
    (sectionV : H → G) (inc : ℂ →+ G) (Z T : I → ℂ)
    (idx : Col I (PairIndex I) ≃ Fin n)
    (Y : Idx → G) (tors : Grid → Idx → G)
    (hy : ∀ i, N • Y (.inl i) = expV (Z i,T i))
    (ht : ∀ y i, N • tors y i = 0)
    (y : Grid) (i : Idx) (z v : ℂ)
    (h : sectionV (u z) + inc v =
      gridPeriodCount I (columnSplit I N (y.toAdd ∘ idx)).1.1.val i • Y i + tors y i) :
    ∃ r : ℕ, r ≤ N ∧ N • (sectionV (u z) + inc v) =
      r • expV (Sum.elim Z (fun _ => 0) i, Sum.elim T (fun _ => 0) i) := by
  let m := (columnSplit I N (y.toAdd ∘ idx)).1.1
  rw [h,smul_add,ht,add_zero,smul_comm]
  cases i with
  | inl j =>
    refine ⟨m.val, (ZMod.val_lt m).le, ?_⟩
    rw [hy]
    rfl
  | inr j =>
    exact ⟨0,Nat.zero_le _,by simp [gridPeriodCount]⟩

#print axioms markedArchVecOrbit
end Q484.HeightFull
