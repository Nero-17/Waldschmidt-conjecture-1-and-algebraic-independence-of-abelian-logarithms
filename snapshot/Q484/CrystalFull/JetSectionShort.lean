import Q484.CrystalFull.JetRate
import Q484.CrystalFull.JetTorsionSlope
import Q484.Crystal.TracePeriodSecant

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve.Affine K)

noncomputable def jetSectionShort (P : E.Point) (b : K) : JetPoint K :=
  ⟨affineCoords E P false + E.b₂/12,
    2*affineCoords E P true + E.a₁*affineCoords E P false + E.a₃, b⟩

set_option maxHeartbeats 1400000 in
theorem jetSection_short_curve (P : E.Point) (b : K) (hp : P ≠ 0) :
    (jetSectionShort E P b).y^2 = 4*(jetSectionShort E P b).x^3 -
      2*(E.c₄/24)*(jetSectionShort E P b).x - E.c₆/216 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have eq := (equation_iff ..).mp h.1
    change (2*y+E.a₁*x+E.a₃)^2 =
      4*(x+E.b₂/12)^3-2*(E.c₄/24)*(x+E.b₂/12)-E.c₆/216
    simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆]
    linear_combination 4*eq

variable [DecidableEq K]

theorem jetSection_short_nz (P : E.Point) (b : K) (hn : (2 : ℕ) • P ≠ 0) :
    (jetSectionShort E P b).y ≠ 0 := by
  intro hy
  apply hn
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    change 2*y + E.a₁*x + E.a₃ = 0 at hy
    rw [two_nsmul]
    apply Point.add_of_Y_eq rfl
    rw [negY]
    linear_combination hy

set_option maxHeartbeats 1600000 in
theorem jetSection_short_chord (P Q : E.Point) (b c d : K) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ne : P ≠ Q) (nn : P ≠ -Q)
    (rep : TraceSlopeRep E (affineCoords E P false) (affineCoords E P true)
      (affineCoords E Q false) (affineCoords E Q true) (b-E.a₁/2) (c-E.a₁/2) (d-E.a₁/2)) :
    ∃ m, JetChord (jetSectionShort E P b) (jetSectionShort E Q c)
      (jetSectionShort E (P+Q) d) m := by
  have sep := (trace_slope_coordinate E Q P hq hp ne nn).symm
  have hb := trace_slope_zeta_pair E _ _ _ _ _ _ _ sep rep
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      change x ≠ u at sep
      change d-E.a₁/2 = b-E.a₁/2+(c-E.a₁/2)-(y-v)/(x-u) at hb
      have hn : ¬ (x = u ∧ y = E.negY u v) := fun e => sep e.1
      rw [Point.add_some hn]
      refine ⟨(y-v)/(x-u)+E.a₁/2,?_,?_,?_,?_,?_⟩
      · exact fun e => sep (add_right_cancel (show x+E.b₂/12 = u+E.b₂/12 from e))
      · exact (jet_short_slope E _ _ _ _ sep).symm
      · have hx := trace_period_change E x y u v sep
        rw [jet_short_slope E _ _ _ _ sep] at hx
        exact hx
      · change 2*E.addY x u y (E.slope x u y v)+E.a₁*E.addX x u (E.slope x u y v)+E.a₃ =
          2*((y-v)/(x-u)+E.a₁/2)*((x+E.b₂/12)-(E.addX x u (E.slope x u y v)+E.b₂/12))-
            (2*y+E.a₁*x+E.a₃)
        rw [addY,negAddY,negY,slope_of_X_ne sep]
        ring
      · change d = b+c-((y-v)/(x-u)+E.a₁/2)
        linear_combination hb

end Q484.CrystalFull
