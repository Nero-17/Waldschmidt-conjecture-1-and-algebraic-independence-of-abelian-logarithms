import Q484.HeightFull.MarkedUnitSlope
import Q484.HeightFull.MarkedUnitCocycle

namespace Q484.Height.MarkedUnit

variable {G L : Type} [AddCommGroup G] [NormedField L]
    (H X : G → L) (q u v : G) (s r : L) (R A D : ℝ)

def InputSlopes (x q r : L) (R : ℝ) : Prop :=
  x ≠ q ∧ ∃ y m n a b : L, m = (y-r)/(2*(x-q)) ∧ n = (y+r)/(2*(x-q)) ∧
    m^2 = x+q+a ∧ n^2 = x+q+b ∧ ‖x‖ ≤ R ∧ ‖q‖ ≤ R ∧ ‖a‖ ≤ R ∧ ‖b‖ ≤ R

variable (hs : s ≠ 0) (h2 : (2 : L) ≠ 0) (hr : r ≠ 0)
    (hu : H u * H (-u) = s^2 * (X q - X u))
    (hv : H v * H (-v) = s^2 * (X q - X v))
    (hw : H (u+v) * H (-(u+v)) = s^2 * (X q - X (u+v)))
    (hn : markedCocycle H (-u) (-v) ≠ 0)
    (ha : ‖(markedCocycle H (-u) (-v))⁻¹‖ ≤ A)
    (bu : InputSlopes (X u) (X q) r R) (bv : InputSlopes (X v) (X q) r R)
    (bw : ‖X q - X (u+v)‖ ≤ D)

include hs h2 hr hu hv hw hn ha bu bv bw in
theorem cocycleSlopeBound :
    ‖markedCocycle H u v‖ ≤ ‖s⁻¹‖^2 * (max D (2 * Real.sqrt (3*R) / ‖r‖))^3 * A := by
  have aux (x : L) (h : InputSlopes x (X q) r R) :
      ‖(X q - x)⁻¹‖ ≤ 2 * Real.sqrt (3*R) / ‖r‖ := by
    obtain ⟨hx,y,m,n,a,b,hm,hn',hma,hnb,X₁,Q₁,A₁,B₁⟩ := h
    rw [← one_div]
    exact slopeInverseBound x y (X q) r m n a b h2 hx hr hm hn' hma hnb R X₁ Q₁ A₁ B₁
  exact cocycle_norm_le H X q u v s hs hu hv hw hn ha
    ((aux _ bu).trans (le_max_right _ _)) ((aux _ bv).trans (le_max_right _ _))
    (bw.trans (le_max_left _ _))

#print axioms cocycleSlopeBound

include hs h2 hr hu hv hw hn ha bu bv bw in
theorem cocycleSlopeUltra [IsUltrametricDist L] :
    ‖markedCocycle H u v‖ ≤ ‖s⁻¹‖^2 * (max D (Real.sqrt R / ‖r‖))^3 * A := by
  have aux (x : L) (h : InputSlopes x (X q) r R) :
      ‖(X q - x)⁻¹‖ ≤ Real.sqrt R / ‖r‖ := by
    obtain ⟨hx,y,m,n,a,b,hm,hn',hma,hnb,X₁,Q₁,A₁,B₁⟩ := h
    rw [← one_div]
    exact slopeInverseUltra x y (X q) r m n a b h2 hx hr hm hn' hma hnb R X₁ Q₁ A₁ B₁
  exact cocycle_norm_le H X q u v s hs hu hv hw hn ha
    ((aux _ bu).trans (le_max_right _ _)) ((aux _ bv).trans (le_max_right _ _))
    (bw.trans (le_max_left _ _))

#print axioms cocycleSlopeUltra
end Q484.Height.MarkedUnit
