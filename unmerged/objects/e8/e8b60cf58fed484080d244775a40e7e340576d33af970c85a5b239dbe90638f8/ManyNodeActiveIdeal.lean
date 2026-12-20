import Q484.JointCrystal.ManyNodeSingleFrequency
import Q484.Smooth.GlobalShiftActive
import Q484.Smooth.GlobalShiftIdeal
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {β : Type} [DecidableEq β] {d k r N : ℕ} [NeZero N]
  (e : Fin r ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d) (z : Fin k → ℤ)
  (a : Fin k × β)

def manyNodeActiveValue : ℤ := if a.2 = (p a.1).1 then -z a.1 else 0

theorem manyNodeActiveBound {m : ℕ} (hz : ∀ i, (z i).natAbs ≤ m) :
    (manyNodeActiveValue p z a).natAbs ≤ m := by
  unfold manyNodeActiveValue
  split <;> simp [hz]

theorem manyNodeActiveSingle (j : Fin d) :
    -activeShift (activeEmbedding e p) z (e.symm (a.1,a.2,j)) =
      (Pi.single (p a.1).2 (manyNodeActiveValue p z a) : Fin d → ℤ) j := by
  by_cases he : (a.2,j) = p a.1
  · have hb : a.2 = (p a.1).1 := congrArg Prod.fst he
    have hj : j = (p a.1).2 := congrArg Prod.snd he
    rw [he]
    change -activeShift (activeEmbedding e p) z (activeEmbedding e p a.1) = _
    simp [activeShift_apply,Pi.single_apply,hj,manyNodeActiveValue,hb]
  · have hn : e.symm (a.1,a.2,j) ∉ Set.range (activeEmbedding e p) := by
      rintro ⟨b,hb⟩
      have t : (b,p b) = (a.1,a.2,j) := e.symm.injective hb
      have ht : b = a.1 := congrArg Prod.fst t
      subst b
      exact he (congrArg Prod.snd t.symm)
    rw [activeShift_rest (activeEmbedding e p) z ⟨_,hn⟩]
    by_cases hj : j = (p a.1).2
    · have hb : a.2 ≠ (p a.1).1 := fun h => he (Prod.ext h hj)
      simp [manyNodeActiveValue,hb]
    · simp [Pi.single_apply,hj]

local notation "G" => Multiplicative (Fin d → ZMod N)
theorem manyNodeActiveIdeal {K : Type} [Field K]
    (M : Fin k × β → Matrix (Fin d) (Fin d) (ZMod N)) (hM : ∀ i, IsUnit (M i))
    (D : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (κ : Fin k × β → (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : Fin k × β → K)
    (hζ : ∀ i, τ (ζ i) = ZMod.stdAddChar (κ i).val)
    (χ : Fin k × β → G → G →* Kˣ)
    (hχ : ∀ i x y, (χ i x y : K) = ζ i ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (J : ℕ) :
    let u := fun _ : Fin d => manyNodeActiveValue p z a
    globalShiftIdeal τ J χ (fun i => curveBoxDual (M i) (hM i) (κ i))
      (fun i => curveBoxDual_bijective (M i) (hM i) (κ i)) D e
      (activeShift (activeEmbedding e p) z) a =
    globalShiftLetter J (manyNodeAxisPhase (M a) (hM a) u (p a.1).2)
      (manyNodeAxisFlow (D a) u (p a.1).2) := by
  intro u
  unfold globalShiftIdeal
  simp only [← Int.cast_neg,manyNodeActiveSingle e p z a]
  rw [manyNodeAxisChar (M a) (hM a) (κ a) τ (ζ a) (hζ a) (χ a) (hχ a) u (p a.1).2]
  unfold manyNodeAxisFlow
  congr 2
  funext i
  simp [Pi.single_apply,u]

#print axioms manyNodeActiveIdeal
end
end Q484.JointCrystal
