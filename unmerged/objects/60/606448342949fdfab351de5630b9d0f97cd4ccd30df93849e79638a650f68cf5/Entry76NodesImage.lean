import Q484.Katz.Entry76Nodes
namespace Q484.Katz
open Q484.JointCrystal Q484.Height Q484.Crystal Q484.Upper Q484.Stopping
variable {I G E D : Type} [LinearOrder I] [IsEmpty I] [Group G]
  [AddCommGroup E] [AddCommGroup D]
  [DistribMulAction G E] [DistribMulAction G D]
  {N : ℕ} [NeZero N]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
  (β : killedBy N E ≃+ ZMod N × ZMod N)

theorem entry76_empty_image (I : Type) [LinearOrder I] [IsEmpty I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (k : ℕ) (e : ℤ) (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hd : ∀ p : ↥pool, p.val ∣ N)
    (cols : ∀ p : ↥pool, ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p.val), A.det = 1 → ∃ g : G,
      ∀ X : PureCopies (ZMod N),
        (doublePure N β₀ β g X).1.map (ZMod.castHom (hd p) (ZMod p.val)) =
          X.1.map (ZMod.castHom (hd p) (ZMod p.val)) ∧
        (doublePure N β₀ β g X).2.map (ZMod.castHom (hd p) (ZMod p.val)) =
          A * X.2.map (ZMod.castHom (hd p) (ZMod p.val))) :
    Nonempty (ActualColumnImage I k e pool hd
      (wordRepresentation k (columnProduct (I:=I) (Γ:=G) 1 (doublePure N β₀ β)))) := by
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  let b : killedBy N (I → E) ≃+ TorsionCoords I N :=
    AddEquiv.ofBijective (0 : killedBy N (I → E) →+ TorsionCoords I N)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  refine ⟨{ E := E
            D := D
            Y := I → E
            P := 0
            Q := 0
            hQ := smul_zero _
            fixed := fun g => smul_zero g
            b := b
            β₀ := β₀
            β := β
            n := 1
            word := ?_
            marks := ?_
            cols := cols }⟩
  · rw [entry76_empty_column]
  · intro p
    refine ⟨by simp,fun u c => ⟨1,fun x => ?_⟩⟩
    exact entry76_empty_marks k e (hd p) _ u c x

#print axioms entry76_empty_image
end Q484.Katz
