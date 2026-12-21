import Q484.HeightFull.ChosenGeneratorEnvelope

namespace Q484.ChartPhysical
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open Q484.Smooth Q484.Local NumberField Q484.HeightGrid
open scoped Classical NumberField
set_option maxHeartbeats 2000000

variable {I B F : Type} [LinearOrder I] [AddCommGroup B] [Field F] [NumberField F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "J" => I ⊕ (Fin 2 ⊕ Fin 2)

theorem threeGridZeroXYHeightN7 (X Y : B → F) {A : ℝ} (ha : 1 ≤ A)
    (hc : ∀ P, N • P = 0 →
      IsIntegral ℤ (((12*N^4:ℕ):F)*X P) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*Y P))
    (harch : ∀ (σ : F →+* ℂ) P, N • P = 0 → ‖σ (X P)‖ ≤ A ∧ ‖σ (Y P)‖ ≤ A) :
    jointEnvelope (K:=F) (fun z => ∃ (y : G) (i : J),
      X (chosenGeneratorBase β (y.toAdd ∘ e.symm) i) = z ∨
      Y (chosenGeneratorBase β (y.toAdd ∘ e.symm) i) = z)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log A) := by
  have hn : 0 < N := NeZero.pos N
  have hd : 0 < 12*N^4 := by positivity
  rw [← max_eq_right ha]
  apply principal_joint_envelope _ _ hd.ne' A
  · rintro _ ⟨y,i,rfl | rfl⟩
    · exact idealClears_natCast (hc _ (chosenGeneratorKilled β (y.toAdd ∘ e.symm) i)).1
    · exact idealClears_natCast (hc _ (chosenGeneratorKilled β (y.toAdd ∘ e.symm) i)).2
  · rintro _ ⟨y,i,rfl | rfl⟩ σ
    · exact (harch σ _ (chosenGeneratorKilled β (y.toAdd ∘ e.symm) i)).1
    · exact (harch σ _ (chosenGeneratorKilled β (y.toAdd ∘ e.symm) i)).2

theorem threeGridZeroRowsHeightN7 (coord : B → Fin 3 → F) (root : ZMod N → F)
    (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P r))
    {A : ℝ} (ha : 1 ≤ A)
    (harch : ∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ r, ‖σ (coord P r)‖ ≤ A)
    (z : G → (J) × Fin 3 → F)
    (hz : ∀ y i, z y i = coord (chosenGeneratorBase β (y.toAdd ∘ e.symm) i.1) i.2) :
    ∀ y, jointEnvelope (K:=F) (fun x => ∃ i, z y i = x)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log A) := by
  intro y
  refine ((chosenGeneratorEnvelope e β coord root hroot hc ha harch).1 y).mono ?_ le_rfl
  rintro x ⟨i,rfl⟩
  exact ⟨.inr (.inl i), (hz y i).symm⟩

#print axioms threeGridZeroXYHeightN7
#print axioms threeGridZeroRowsHeightN7
end Q484.ChartPhysical
