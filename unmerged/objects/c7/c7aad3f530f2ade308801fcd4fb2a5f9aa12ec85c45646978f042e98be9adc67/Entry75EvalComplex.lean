import Q484.JointCrystal.Entry75EvalBase
import Q484.Crystal.TraceRationalFormula

namespace Q484.JointCrystal
open Q484.Crystal Filter
set_option maxHeartbeats 900000
variable {F : Type*} [Field F] [Algebra F ℂ] (E : WeierstrassCurve F)
  (W : WeierstrassCurve ℂ) [W.IsElliptic]
local notation "U" => E.toAffine.FunctionField

private theorem coeffValue {w : LaurentSeries ℂ} {x : ℂ} (h : traceExpansion w x) :
    w.coeff 0 = x := by
  obtain ⟨a,rfl,ha⟩ := h
  change (a : LaurentSeries ℂ).coeff 0 = x
  simpa [PowerSeries.coeff_coe] using ha

theorem entry75EvalComplexStrong (h : E.map (algebraMap F ℂ) = W) :
    ∃ ev : U → W.toAffine.Point → ℂ,
      (∀ x y P, ev (x+y) P = ev x P + ev y P) ∧
      (∀ x y, ∀ᶠ P in cofinite, ev (x*y) P = ev x P * ev y P) ∧
      (∀ c P, ev (algebraMap F U c) P = algebraMap F ℂ c) ∧
      (∀ c x P, ev (algebraMap F U c * x) P = algebraMap F ℂ c * ev x P) ∧
      ∀ P, P ≠ 0 →
        ev (traceGenericX E.toAffine) P = affineCoords W.toAffine P false ∧
        ev (traceGenericY E.toAffine) P = affineCoords W.toAffine P true ∧
        (∀ c, ev (traceGenericX E.toAffine + algebraMap F U c) P =
          affineCoords W.toAffine P false + algebraMap F ℂ c) ∧
        ev (2 * traceGenericY E.toAffine + algebraMap F U E.a₁ * traceGenericX E.toAffine +
          algebraMap F U E.a₃) P = 2 * affineCoords W.toAffine P true +
            W.a₁ * affineCoords W.toAffine P false + W.a₃ := by
  classical
  obtain ⟨φ,hc,hx,hy⟩ := entry75EvalBase E W h
  obtain ⟨A⟩ := trace_atlas W.toAffine
  let ev := fun (x : U) (P : W.toAffine.Point) => (A.F P (φ x)).coeff 0
  have add (x y : U) (P) : ev (x+y) P = ev x P + ev y P := by
    simp only [ev,map_add,HahnSeries.coeff_add]
  have const (c : F) (P) : ev (algebraMap F U c) P = algebraMap F ℂ c := by
    unfold ev
    rw [hc, (A.F P).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    simp
  have scal (c : F) (x : U) (P) :
      ev (algebraMap F U c * x) P = algebraMap F ℂ c * ev x P := by
    unfold ev
    rw [map_mul,hc,map_mul,(A.F P).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    simp
    exact Algebra.smul_def _ _
  refine ⟨ev,add,?_,const,scal,?_⟩
  · intro x y
    have eq := map_mul (trace_function_germ A.F A.regular) (φ x) (φ y)
    change ((fun P => (A.F P (φ x * φ y)).coeff 0) : Germ (cofinite : Filter W.toAffine.Point) ℂ) =
      ((ev x) : Germ (cofinite : Filter W.toAffine.Point) ℂ) *
      ((ev y) : Germ (cofinite : Filter W.toAffine.Point) ℂ) at eq
    rw [← Germ.coe_mul, ← map_mul] at eq
    exact Germ.coe_eq.mp eq
  · intro P hp
    have xy : ev (traceGenericX E.toAffine) P = affineCoords W.toAffine P false ∧
        ev (traceGenericY E.toAffine) P = affineCoords W.toAffine P true := by
      unfold ev
      rw [hx,hy]
      cases P with
      | zero => exact (hp rfl).elim
      | some x y hxy =>
        exact ⟨coeffValue (A.expansion x y hxy).1,coeffValue (A.expansion x y hxy).2⟩
    refine ⟨xy.1,xy.2,fun c => by rw [add,xy.1,const],?_⟩
    have h₁ : algebraMap F ℂ E.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ h
    have h₃ : algebraMap F ℂ E.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ h
    rw [two_mul,add,add,add,scal,const,xy.1,xy.2,h₁,h₃,two_mul]

theorem entry75EvalComplex (h : E.map (algebraMap F ℂ) = W) :
    ∃ ev : U → W.toAffine.Point → ℂ,
      (∀ x y, ∀ᶠ P in cofinite, ev (x+y) P = ev x P + ev y P) ∧
      (∀ x y, ∀ᶠ P in cofinite, ev (x*y) P = ev x P * ev y P) ∧
      (∀ x : F, ∀ᶠ P in cofinite, ev (algebraMap F U x) P = algebraMap F ℂ x) ∧
      (∀ P ≠ 0, ev (traceGenericX E.toAffine) P = affineCoords W.toAffine P false) ∧
      (∀ P ≠ 0, ev (traceGenericY E.toAffine) P = affineCoords W.toAffine P true) ∧
      (∀ P ≠ 0, ev (traceGenericX E.toAffine + algebraMap F U (E.b₂/12)) P =
        affineCoords W.toAffine P false + algebraMap F ℂ (E.b₂/12)) ∧
      (∀ P ≠ 0, ev (2*traceGenericY E.toAffine + algebraMap F U E.a₁*traceGenericX E.toAffine +
        algebraMap F U E.a₃) P = 2*affineCoords W.toAffine P true +
        algebraMap F ℂ E.a₁ * affineCoords W.toAffine P false + algebraMap F ℂ E.a₃) := by
  obtain ⟨ev,add,mul,const,_,point⟩ := entry75EvalComplexStrong E W h
  refine ⟨ev,fun x y => Eventually.of_forall (add x y),mul,
    fun x => Eventually.of_forall (const x),fun P hp => (point P hp).1,
    fun P hp => (point P hp).2.1,fun P hp => (point P hp).2.2.1 _,?_⟩
  intro P hp
  rw [show algebraMap F ℂ E.a₁ = W.a₁ from congrArg WeierstrassCurve.a₁ h,
    show algebraMap F ℂ E.a₃ = W.a₃ from congrArg WeierstrassCurve.a₃ h]
  exact (point P hp).2.2.2

#print axioms entry75EvalComplex
end Q484.JointCrystal


