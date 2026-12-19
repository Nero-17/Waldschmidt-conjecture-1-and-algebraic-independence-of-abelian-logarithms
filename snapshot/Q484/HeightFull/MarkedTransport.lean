import Q484.HeightFull.MarkedLiftGround
namespace Q484.HeightFull
open scoped Classical
variable {F : Type} [Field F] {D E : WeierstrassCurve.Affine F}

noncomputable def markedTransport (h : D = E) : D.Point ≃+ E.Point := by
  subst E
  exact AddEquiv.refl _

theorem markedTransport_x (h : D = E) (P : D.Point) : markedX (markedTransport h P) = markedX P := by
  subst E
  rfl

theorem markedTransport_y (h : D = E) (P : D.Point) : markedY (markedTransport h P) = markedY P := by
  subst E
  rfl

#print axioms markedTransport_x
#print axioms markedTransport_y
end Q484.HeightFull
