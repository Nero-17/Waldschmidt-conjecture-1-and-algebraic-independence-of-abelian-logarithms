import Q484.CrystalFull.TransportActualChange
import Q484.Crystal.TraceChangeRational
import Q484.Crystal.TraceRatBetween

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

theorem deuring72_conjugate_rational {L : Type*} [Field L] [IsAlgClosed L] [Infinite L]
    [DecidableEq L] (D : WeierstrassCurve L) [D.IsElliptic] (v : VariableChange L)
    (Y : WeierstrassCurve L) [Y.IsElliptic] (h : v • D = Y) :
    ∃ e : D.toAffine.Point ≃+ Y.toAffine.Point,
      (∀ x, e x = traceChangeTo D v Y h x) ∧
      traceLinearCoords e ∧ traceLinearCoords e.symm ∧
      ∀ a : AddMonoid.End Y.toAffine.Point, TraceRationalMap a →
        ∃ b : AddMonoid.End D.toAffine.Point, TraceRationalMap b ∧
          (∀ x, e (b x) = a (e x)) ∧ ∀ x, b x = e.symm (a (e x)) := by
  classical
  subst Y
  obtain ⟨e,he,hl,hi⟩ := transport_actual_change D v
  refine ⟨e,he,hl,hi,?_⟩
  intro a ha
  obtain ⟨A⟩ := trace_atlas D.toAffine
  obtain ⟨C⟩ := trace_atlas (v • D).toAffine
  haveI : Finite e.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  haveI : Finite e.symm.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  have r := (trace_rational_map_iff A C e.toAddMonoidHom).mpr (trace_linear_pull A C e hl)
  have s := (trace_rational_map_iff C A e.symm.toAddMonoidHom).mpr (trace_linear_pull C A e.symm hi)
  refine ⟨e.symm.toAddMonoidHom.comp (a.comp e.toAddMonoidHom),
    trace_rational_between_auto _ _ (trace_rational_between_auto _ _ r ha) s,?_,fun _ => rfl⟩
  exact fun x => e.apply_symm_apply (a (e x))

end Q484.CrystalFull
