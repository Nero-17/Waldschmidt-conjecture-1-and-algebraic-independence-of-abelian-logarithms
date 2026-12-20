import Q484.HeightFull.H23FrameRatio
import Q484.HeightFull.MarkedArchSigmaExists
namespace Q484.Height
open Q484.HeightFull Filter
theorem h23ZeroMark {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A] [Infinite A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x)
    (frame : T → ℂ)
    (translate : ∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y)
    (normal : ∀ x, frame (s x) = 1)
    {g₂ : L} {X Y : A → L} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y S log)
    (c : ℂ) :
    (∀ y z, frame (y + z) = frame y * frame z *
      cubeValue (sigmaLead (thetaRigid c S)) (log (p y)) (log (p z)) (log 0)) ↔
    ∀ x y, s (x+y) = s x + s y := by
  rw [h23FrameRatio i p ker s sec frame translate normal
    (fun x y => cubeValue (sigmaLead (thetaRigid c S)) (log x) (log y) (log 0))]
  have one (x y : A) :
      cubeValue (sigmaLead (thetaRigid c S)) (log x) (log y) (log 0) = 1 := by
    rw [cubeValue_sigma d.periods, ← d.periods.cycle, d.zeroValue]
  constructor
  · intro h x y
    obtain ⟨m,hm,he⟩ := h x y
    rw [one] at he
    have hz : m = 0 := by
      apply Additive.toMul.injective
      apply Units.ext
      apply (algebraMap L ℂ).injective
      exact he.trans (map_one (algebraMap L ℂ)).symm
    rw [hz,map_zero] at hm
    exact (sub_eq_zero.mp hm.symm).symm
  · intro h x y
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero,h,sub_self]
    · rw [one]
      exact map_one (algebraMap L ℂ)
#print axioms h23ZeroMark
end Q484.Height
