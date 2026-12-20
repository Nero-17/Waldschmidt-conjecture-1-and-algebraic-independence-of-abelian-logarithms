import Q484.CrystalFull.TransportActualChange

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
variable {K : Type} [Field K]

private theorem changePoints75 {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    (W Y : WeierstrassCurve L) [W.IsElliptic] [Y.IsElliptic]
    (v : VariableChange L) (h : v • W = Y) :
    ∃ e : W.toAffine.Point ≃+ Y.toAffine.Point, ∀ x y (p : W.toAffine.Nonsingular x y),
      ∃ q : Y.toAffine.Nonsingular (traceChangeX v x) (traceChangeY v x y),
        e (.some x y p) = .some _ _ q := by
  subst Y
  obtain ⟨e,he,_⟩ := transport_actual_change W v
  refine ⟨e,fun x y p => ⟨(trace_change_iff W v x y).mpr p,?_⟩⟩
  exact he _

theorem entry75VariablePoints (W Y : WeierstrassCurve K) [W.IsElliptic] [Y.IsElliptic]
    (v : VariableChange K) (h : v • W = Y)
    (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L] [Algebra K L] [Algebra L ℂ] :
    ∃ (e : (W.toAffine.baseChange L).Point ≃+ (Y.toAffine.baseChange L).Point)
      (_c : ((W.toAffine.baseChange L).baseChange ℂ).Point ≃+
        ((Y.toAffine.baseChange L).baseChange ℂ).Point),
      ∀ (g : L ≃ₐ[K] L) x, e (Point.map (W' := W.toAffine) g.toAlgHom x) =
        Point.map (W' := Y.toAffine) g.toAlgHom (e x) := by
  classical
  have hl : v.map (algebraMap K L) • W.map (algebraMap K L) = Y.map (algebraMap K L) := by
    rw [WeierstrassCurve.map_variableChange,h]
  letI : (W.toAffine.baseChange L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  letI : (Y.toAffine.baseChange L).IsElliptic := inferInstanceAs (Y.map (algebraMap K L)).IsElliptic
  have base : ∃ e : (W.toAffine.baseChange L).Point ≃+ (Y.toAffine.baseChange L).Point,
      ∀ x y (p : (W.toAffine.baseChange L).Nonsingular x y),
        ∃ q : (Y.toAffine.baseChange L).Nonsingular (traceChangeX (v.map (algebraMap K L)) x)
          (traceChangeY (v.map (algebraMap K L)) x y), e (.some x y p) = .some _ _ q :=
    changePoints75 _ _ _ hl
  obtain ⟨e,he⟩ := base
  have hc := congrArg (fun Z : WeierstrassCurve L => Z.map (algebraMap L ℂ)) hl
  simp only [← WeierstrassCurve.map_variableChange] at hc
  obtain ⟨c,_⟩ := changePoints75 _ _ _ hc
  refine ⟨e,c,?_⟩
  intro g x
  cases x with
  | zero =>
    change e 0 = Point.map (W' := Y.toAffine) g.toAlgHom (e 0)
    rw [map_zero]
    rfl
  | some x y p =>
    obtain ⟨q,hq⟩ := he x y p
    rw [hq,Point.map_some,Point.map_some]
    rw [(he _ _ _).choose_spec,Point.some.injEq]
    simp [traceChangeX,traceChangeY,VariableChange.map]

#print axioms entry75VariablePoints
end Q484.JointCrystal
