import Q484.HeightFull.H23FrameRatio
import Q484.HeightFull.MarkedArchSigmaExists
namespace Q484.Height
open Q484.HeightFull Filter
theorem h23Cube {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A] [Infinite A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x)
    (frame : T → ℂ)
    (translate : ∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y)
    (normal : ∀ x, frame (s x) = 1)
    {g₂ : L} {X Y : A → L} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y S log)
    (q : A) (c : ℂ)
    (generic : ∀ x, ∀ᶠ y in cofinite, ∃ m, i m = s x + s y - s (x + y) ∧
      algebraMap L ℂ (m.toMul : L) = sigmaMultiply S (log x) (log y) (log q)) :
    ∀ y z, frame (y + z) = frame y * frame z *
      cubeValue (sigmaLead (thetaRigid c S)) (log (p y)) (log (p z)) (log q) := by
  obtain ⟨D,hD⟩ := markedArchSigmaExists d
  have good (x : A) : ∀ᶠ y in cofinite, i (D.μ x y q) = s x + s y - s (x+y) := by
    filter_upwards [generic x] with y hy
    obtain ⟨m,hm,he⟩ := hy
    have eq : D.μ x y q = m :=
      Additive.toMul.injective (Units.ext ((algebraMap L ℂ).injective ((hD x y q).trans he.symm)))
    rw [eq,hm]
  apply (h23FrameRatio i p ker s sec frame translate normal
    (fun x y => cubeValue (sigmaLead (thetaRigid c S)) (log x) (log y) (log q))).mpr
  intro x y
  refine ⟨D.μ x y q, ?_, ?_⟩
  · have shift : Tendsto (fun z : A => y + z) cofinite cofinite :=
      (show Function.Injective (fun z : A => y + z) from fun _ _ h => add_left_cancel h).tendsto_cofinite
    obtain ⟨z,hz,hy,hx⟩ := ((good (x+y)).and ((good y).and (shift.eventually (good x)))).exists
    have e := congrArg i (D.assoc x y z q)
    rw [map_add, map_add, hz, hy, hx, add_assoc x y z] at e
    exact add_right_cancel (e.trans (by abel : _ = (s x + s y - s (x+y)) +
      (s (x+y) + s z - s (x+(y+z)))))
  · rw [cubeValue_sigma d.periods]
    exact hD x y q
#print axioms h23Cube
end Q484.Height
