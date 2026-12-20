import Q484.Crystal.ExceptionMulti
import Q484.JointCrystal.CMReferenceUpper

namespace Q484.ExceptionMulti

open Cardinal
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]

/-- Common normalized frame in a chart with algebraic first-column slope.
Each algebraic change of basis includes its comparison sign. -/
def HasAlgebraicSlope (K : Type) [Field K] [Algebra K F]
    (M : ι → Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ (u : ι → F) (t b : F) (z : K) (A : ι → Matrix (Fin 2) (Fin 2) K),
    ∀ i j k, M i j k =
      (if j = 0 then u i else (u i)⁻¹) *
      (algebraMap K F (A i j 0) * (if k = 0 then t else b) +
       algebraMap K F (A i j 1) * (if k = 0 then algebraMap K F z * t
          else algebraMap K F z * b + t⁻¹))

theorem frame_trdeg_le (M : ι → Matrix (Fin 2) (Fin 2) F)
    (h : HasAlgebraicSlope K M) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (Set.range fun p : ι × Fin 2 × Fin 2 =>
      M p.1 p.2.1 p.2.2)) ≤ (Fintype.card ι : Cardinal) + 2 := by
  classical
  obtain ⟨u,t,b,z,A,hm⟩ := h
  let y := Sum.elim u (fun j : Fin 2 => if j = 0 then t else b)
  refine (Q484.JointCrystal.cmReferenceUpper _ (Finset.univ.image y) ?_).trans ?_
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, y] using
      frame_field_le u t b z A M hm
  · have hc : (Finset.univ.image y).card ≤ Fintype.card ι + 2 := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := y))
    exact_mod_cast hc

theorem no_algebraic_slope_of_frame_trdeg_gt (M : ι → Matrix (Fin 2) (Fin 2) F)
    (h : (Fintype.card ι : Cardinal) + 2 <
      Algebra.trdeg K ↥(IntermediateField.adjoin K (Set.range fun p : ι × Fin 2 × Fin 2 =>
        M p.1 p.2.1 p.2.2))) : ¬ HasAlgebraicSlope K M :=
  fun hs => (not_le_of_gt h) (frame_trdeg_le M hs)

#print axioms frame_trdeg_le
#print axioms no_algebraic_slope_of_frame_trdeg_gt
end Q484.ExceptionMulti
