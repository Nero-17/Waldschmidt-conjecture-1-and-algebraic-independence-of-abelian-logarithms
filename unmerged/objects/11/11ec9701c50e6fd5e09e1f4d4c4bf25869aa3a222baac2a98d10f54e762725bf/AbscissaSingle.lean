import Q484.Projection.GGKEnvelope
import Q484.AddChange.LetterSum

namespace Q484.HeightFull
open Q484.Local Q484.AddChange

variable {F : Type*} [Field F] [NumberField F] {x : F} {D : ℝ}

theorem abscissaSingle (h : affineHeight (fun _ : Unit => x) ≤ D) :
    jointEnvelope (fun z => x = z) D :=
  (joint_of_affine (fun _ : Unit => x)).mono (fun _ hz => ⟨(),hz⟩) h

theorem abscissaSingle_iff :
    jointEnvelope (fun z => x = z) D ↔
      Height.logHeight (fun i : Option Unit => i.elim (1 : F) (fun _ => x)) /
        (Module.finrank ℚ F : ℝ) ≤ D := by
  refine ⟨fun h => affine_of_joint (fun _ : Unit => x) ?_, fun h => abscissaSingle h⟩
  exact h.mono (fun _ hz => hz.choose_spec) le_rfl

#print axioms abscissaSingle
#print axioms abscissaSingle_iff
end Q484.HeightFull
