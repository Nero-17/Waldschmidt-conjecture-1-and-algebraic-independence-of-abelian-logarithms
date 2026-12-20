import Q484.HeightFull.MarkedUnitInverse
import Q484.HeightFull.MarkedUnitFourSlope

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]
    (H X Z : G → L) (q u v : G) (s r : L) (R D : ℝ)

def FourInverse (H X Z : G → L) (q u v : G) (s : L) (R : ℝ) : Prop :=
  (markedCocycle H u v)⁻¹ = s * (Z u + Z v + Z q - Z (u+v+q)) ∧
  ∃ d : G, let m := fun x y => Z (x+y) - Z x - Z y
           SlopeControl X m R d (q-d) ∧ SlopeControl X m R u d ∧
           SlopeControl X m R v (q-d) ∧ SlopeControl X m R (u+d) (v+q-d)

variable (hs : s ≠ 0) (h2 : (2 : L) ≠ 0) (hr : r ≠ 0)
    (hu : H u * H (-u) = s^2 * (X q - X u))
    (hv : H v * H (-v) = s^2 * (X q - X v))
    (hw : H (u+v) * H (-(u+v)) = s^2 * (X q - X (u+v)))
    (hn : markedCocycle H (-u) (-v) ≠ 0)
    (bu : InputSlopes (X u) (X q) r R) (bv : InputSlopes (X v) (X q) r R)
    (bw : ‖X q - X (u+v)‖ ≤ D)
    (hf : FourInverse H X Z q u v s R) (hb : FourInverse H X Z q (-u) (-v) s R)

include hs h2 hr hu hv hw hn bu bv bw hf hb in
theorem cocycleDirectBound :
    max ‖markedCocycle H u v‖ ‖(markedCocycle H u v)⁻¹‖ ≤
      max (‖s⁻¹‖^2 * (max D (2 * Real.sqrt (3*R) / ‖r‖))^3) 1 * (‖s‖ * (4 * Real.sqrt (3*R))) := by
  have aux (x y : G) (h : FourInverse H X Z q x y s R) :
      ‖(markedCocycle H x y)⁻¹‖ ≤ ‖s‖ * (4 * Real.sqrt (3*R)) := by
    obtain ⟨he,d,a,b,c,e⟩ := h
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_left (fourSlopeBound x y q d X
      (fun i j => Z (i+j) - Z i - Z j) R Z (fun _ _ => rfl) a b c e) (norm_nonneg _)
  have ha := aux u v hf
  have hp := (norm_nonneg _).trans ha
  refine max_le ((cocycleSlopeBound H X q u v s r R _ D hs h2 hr hu hv hw hn
    (aux (-u) (-v) hb) bu bv bw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) ?_
  exact ha.trans (le_mul_of_one_le_left hp (le_max_right _ _))

#print axioms cocycleDirectBound

include hs h2 hr hu hv hw hn bu bv bw hf hb in
theorem cocycleDirectUltra [IsUltrametricDist L] :
    max ‖markedCocycle H u v‖ ‖(markedCocycle H u v)⁻¹‖ ≤
      max (‖s⁻¹‖^2 * (max D (Real.sqrt R / ‖r‖))^3) 1 * (‖s‖ * Real.sqrt R) := by
  have aux (x y : G) (h : FourInverse H X Z q x y s R) :
      ‖(markedCocycle H x y)⁻¹‖ ≤ ‖s‖ * Real.sqrt R := by
    obtain ⟨he,d,a,b,c,e⟩ := h
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_left (fourSlopeUltra x y q d X
      (fun i j => Z (i+j) - Z i - Z j) R Z (fun _ _ => rfl) a b c e) (norm_nonneg _)
  have ha := aux u v hf
  have hp := (norm_nonneg _).trans ha
  refine max_le ((cocycleSlopeUltra H X q u v s r R _ D hs h2 hr hu hv hw hn
    (aux (-u) (-v) hb) bu bv bw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) ?_
  exact ha.trans (le_mul_of_one_le_left hp (le_max_right _ _))

#print axioms cocycleDirectUltra
end Q484.Height.MarkedUnit
