import Q484.HeightFull.ChosenGeneratorPoint
import Q484.HeightFull.ChosenJetIdealRows
import Q484.Smooth.Principal
import Q484.Local.LiftEnvelope
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open Q484.Smooth Q484.Local NumberField
noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 2000000
variable {I B F : Type} [LinearOrder I] [AddCommGroup B] [Field F] [NumberField F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenGeneratorKilled (w : Col I (PairIndex I) → ZMod N)
    (i : I ⊕ (Fin 2 ⊕ Fin 2)) : N • chosenGeneratorBase β w i = 0 := by
  rcases i with i | (i|i)
  · exact (β.symm ((columnSplit I N w).1.2.1 i)).property
  · exact (β.symm ((columnSplit I N w).2.2 0 i,(columnSplit I N w).2.2 1 i)).property
  · exact (β.symm ((columnSplit I N w).2.1 0 i,(columnSplit I N w).2.1 1 i)).property

theorem chosenGeneratorIntegral (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P r))
    (y : G) (i : ChosenGenerator I (PairIndex I)) :
    IsIntegral ℤ (((12*N^4:ℕ):F)*chosenGeneratorPoint e β coord root y i) := by
  let w := y.toAdd ∘ e.symm
  let t := (columnSplit I N w).1
  have hn : 0 < N := NeZero.pos N
  rcases i with _ | (⟨j,r⟩|⟨j,b⟩)
  · change IsIntegral ℤ (((12*N^4:ℕ):F)*((t.1.val:F)/N))
    have h0 : (N:F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    convert (isIntegral_natCast (R:=ℤ) (B:=F) (12*N^3*t.1.val)) using 1
    push_cast
    field_simp
  · exact hc _ (chosenGeneratorKilled β w j) r
  · apply (isIntegral_natCast (R:=ℤ) (B:=F) (12*N^4)).mul
    apply IsIntegral.of_pow hn
    change IsIntegral ℤ ((if b then root (t.2.2 j) else (root (t.2.2 j))⁻¹)^N)
    cases b <;> simp [inv_pow,hroot,isIntegral_one]

theorem chosenGeneratorArch (hroot : ∀ t, root t ^ N = 1)
    (σ : F →+* ℂ) {A : ℝ} (ha : 1 ≤ A)
    (hc : ∀ P, N • P = 0 → ∀ r, ‖σ (coord P r)‖ ≤ A)
    (y : G) (i : ChosenGenerator I (PairIndex I)) :
    ‖σ (chosenGeneratorPoint e β coord root y i)‖ ≤ A := by
  let w := y.toAdd ∘ e.symm
  let t := (columnSplit I N w).1
  have hn : 0 < N := NeZero.pos N
  rcases i with _ | (⟨j,r⟩|⟨j,b⟩)
  · change ‖σ ((t.1.val:F)/N)‖ ≤ A
    rw [map_div₀,map_natCast,map_natCast,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact (div_le_one_of_le₀ (by exact_mod_cast t.1.val_lt.le) (Nat.cast_nonneg N)).trans ha
  · exact hc _ (chosenGeneratorKilled β w j) r
  · have hp : (chosenGeneratorPoint e β coord root y (.inr (.inr (j,b))))^N = 1 := by
      change (if b then root (t.2.2 j) else (root (t.2.2 j))⁻¹)^N = 1
      cases b <;> simp [inv_pow,hroot]
    refine le_trans ?_ ha
    by_contra! h
    have hi := one_lt_pow₀ h hn.ne'
    rw [← norm_pow, ← map_pow, hp, map_one,norm_one] at hi
    exact lt_irrefl _ hi

#print axioms chosenGeneratorIntegral
#print axioms chosenGeneratorArch
end
end Q484.HeightGrid
