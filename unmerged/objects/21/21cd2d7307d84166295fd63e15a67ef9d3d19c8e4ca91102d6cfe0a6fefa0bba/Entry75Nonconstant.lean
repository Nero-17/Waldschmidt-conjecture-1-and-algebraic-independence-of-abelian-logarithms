import Q484.Crystal.TraceFormulaCompose
import Q484.Crystal.TraceMultiply
import Q484.Crystal.AvoidVertical

namespace Q484.JointCrystal
open Filter Q484.Crystal WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] {V : WeierstrassCurve.Affine L}
  [V.IsElliptic] [DecidableEq V.FunctionField]

private theorem sign75 (P Q : V.Point) (h : affineCoords V P false = affineCoords V Q false)
    (nz : affineCoords V Q false ≠ 0) :
    (affineCoords V P true = affineCoords V Q true → P = Q) ∧
    (affineCoords V P true ≠ affineCoords V Q true → P = -Q) := by
  cases Q with
  | zero => exact (nz rfl).elim
  | some x y hy =>
    cases P with
    | zero => exact (nz h.symm).elim
    | some a b hb =>
      change a = x at h
      subst a
      change (b = y → _) ∧ (b ≠ y → _)
      constructor
      · rintro rfl
        rfl
      · intro ne
        have e := hb.1
        have f := hy.1
        rw [V.equation_iff] at e f
        have prod : (b-y) * (b-V.negY x y) = 0 := by
          unfold WeierstrassCurve.Affine.negY
          linear_combination e - f
        have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne))
        rw [Point.neg_some, Point.some.injEq]
        exact ⟨rfl,eq⟩

private theorem scalar75 {G : Type*} [AddCommGroup G] [Infinite G]
    (a : AddMonoid.End G) (n : ℤ) (h : ∀ᶠ x in cofinite, a x = n • x) :
    ∀ x, a x = n • x := by
  intro x
  have shift : ∀ᶠ y in cofinite, a (y+x) = n • (y+x) := by
    have hf : Set.Finite {z | ¬ a z = n • z} := h
    exact hf.preimage ((show Function.Injective (fun y : G => y + x) from
      fun _ _ e => add_right_cancel e).injOn)
  obtain ⟨y,hy,hyx⟩ := (h.and shift).exists
  rw [map_add,hy,smul_add] at hyx
  exact add_left_cancel hyx

theorem entry75Nonconstant [IsAlgClosed L] [Infinite L]
    (A : TraceAtlas V) (a : AddMonoid.End V.Point)
    (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x) (n : ℤ)
    (u : V.FunctionField →ₐ[L] V.FunctionField)
    (ev : tracePullEval A (a - n • 1) u) : u (traceGenericX V) ≠ traceGenericX V := by
  intro eq
  letI : Infinite V.Point := infinite_affine_points V
  let b : AddMonoid.End V.Point := a - n • 1
  unfold tracePullEval at ev
  rw [eq] at ev
  have rat : TraceRat A (fun P => affineCoords V (b P) true) :=
    ⟨u (traceGenericY V), ev.mono fun _ t => t.2⟩
  have idrat : TraceRat A (fun P => affineCoords V P true) :=
    ⟨traceGenericY V,(trace_atlas_eval A).mono fun _ t => t.2⟩
  have s : ∀ᶠ P in cofinite, (affineCoords V (b P) true = affineCoords V P true → b P = P) ∧
      (affineCoords V (b P) true ≠ affineCoords V P true → b P = -P) := by
    filter_upwards [ev,trace_atlas_eval A,avoid_vertical_abscissa V 0] with P hp hx hz
    exact sign75 (b P) P (hp.1.symm.trans hx.1) hz.2
  rcases rat.dichotomy idrat with e|e
  · obtain ⟨x,hx⟩ := ns (n+1)
    apply hx
    apply scalar75 a (n+1) _ x
    filter_upwards [s,e] with P hp he
    have heq : a P - n • P = P := hp.1 he
    rw [add_smul,one_smul,add_comm]
    exact sub_eq_iff_eq_add.mp heq
  · obtain ⟨x,hx⟩ := ns (n-1)
    apply hx
    apply scalar75 a (n-1) _ x
    filter_upwards [s,e] with P hp he
    have heq : a P - n • P = -P := hp.2 he
    rw [sub_smul,one_smul,sub_eq_add_neg,add_comm]
    exact sub_eq_iff_eq_add.mp heq

#print axioms entry75Nonconstant
end Q484.JointCrystal
