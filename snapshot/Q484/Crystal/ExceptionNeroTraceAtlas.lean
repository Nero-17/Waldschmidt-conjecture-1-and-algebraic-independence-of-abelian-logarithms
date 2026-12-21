import Q484.Crystal.TraceEndRing

namespace Q484.Crystal.NeroFirstCopy
open Filter MvPolynomial WeierstrassCurve.Affine
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]

/-- A translated affine chart about every point, with both denominators
nonvanishing on the chart. The constant zero map is treated separately. -/
def traceTranslated (φ : V.Point →+ W.Point) : Prop :=
  φ = 0 ∨ ∀ x : V.Point, ∃ (a : V.Point) (U : Set V.Point)
    (P Q : Bool → MvPolynomial Bool L), x ∈ U ∧ U ∈ cofinite ∧
      ∀ t ∈ U, t + a ≠ 0 ∧ φ t + φ a ≠ 0 ∧
        ∀ b, eval (affineCoords V (t + a)) (Q b) ≠ 0 ∧
          eval (affineCoords V (t + a)) (P b) / eval (affineCoords V (t + a)) (Q b) =
            affineCoords W (φ t + φ a) b

theorem traceTranslated_iff [Infinite V.Point] (φ : V.Point →+ W.Point) :
    traceTranslated φ ↔ TraceRationalMap φ := by
  classical
  constructor
  · rintro (rfl | charts)
    · refine ⟨fun _ => 0, fun _ => 1, Eventually.of_forall fun p b => ?_⟩
      rw [map_one,map_zero,zero_div]
      exact ⟨one_ne_zero,rfl⟩
    obtain ⟨a,U,P,Q,_,hu,h⟩ := charts 0
    refine ⟨P,Q,?_⟩
    have inj : Function.Injective (fun t : V.Point => t - a) :=
      fun u v e => by simpa using congrArg (fun z => z + a) e
    have ev : ∀ᶠ p in cofinite, p - a ∈ U := inj.tendsto_cofinite hu
    filter_upwards [ev] with p hp
    simpa only [← map_add, sub_add_cancel] using (h (p-a) hp).2.2
  · intro h
    by_cases hz : φ = 0
    · exact Or.inl hz
    haveI := trace_rational_finite φ h hz (trace_two_surjective_auto V)
    obtain ⟨P,Q,hpq⟩ := h
    have neV : ∀ᶠ z : V.Point in cofinite, z ≠ 0 := by
      change {z : V.Point | ¬ z ≠ 0}.Finite
      simpa using Set.finite_singleton (0 : V.Point)
    have neW : ∀ᶠ z : W.Point in cofinite, z ≠ 0 := by
      change {z : W.Point | ¬ z ≠ 0}.Finite
      simpa using Set.finite_singleton (0 : W.Point)
    have ev := (hpq.and neV).and ((trace_kernel_cofinite φ).eventually neW)
    obtain ⟨y,hy⟩ := ev.exists
    right
    intro x
    let a := y - x
    have inj : Function.Injective (fun t : V.Point => t + a) := fun _ _ e => add_right_cancel e
    refine ⟨a, {t | ((∀ b, eval (affineCoords V (t+a)) (Q b) ≠ 0 ∧
      eval (affineCoords V (t+a)) (P b) / eval (affineCoords V (t+a)) (Q b) =
        affineCoords W (φ (t+a)) b) ∧ t+a ≠ 0) ∧ φ (t+a) ≠ 0}, P,Q,?_,
        inj.tendsto_cofinite ev,?_⟩
    · simp only [Set.mem_setOf_eq, show x + a = y by unfold a; abel]
      exact hy
    · intro t ht
      rw [← map_add]
      exact ⟨ht.1.2, ht.2, ht.1.1⟩

theorem traceEnd_local_iff [Infinite V.Point] (φ : AddMonoid.End V.Point) :
    φ ∈ traceEndRing V ↔ traceTranslated φ := (traceTranslated_iff φ).symm

#print axioms traceEnd_local_iff
end Q484.Crystal.NeroFirstCopy
