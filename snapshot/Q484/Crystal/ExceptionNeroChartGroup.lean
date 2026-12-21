import Q484.Crystal.ExceptionNeroTracePoints
import Q484.Crystal.ExceptionNeroOrigin
import Q484.Crystal.ExceptionNeroChord

namespace Q484.Crystal.NeroFirstCopy
noncomputable def traceChartGroup {P G : Type} [AddCommGroup P] [Infinite P] [Group G]
    (e : {x : P // x ≠ 0} ≃ {g : G // g ≠ 1})
    (law : ∀ x y : P, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x →
      exceptionNeroOrigin e (x+y) = exceptionNeroOrigin e x * exceptionNeroOrigin e y) :
    G ≃* Multiplicative P :=
  tracePointsOfChart _ (exceptionNeroOrigin_zero e) (exceptionNeroOrigin_bijOn e)
    (nero_chord_cofinite _ law)

#print axioms traceChartGroup
end Q484.Crystal.NeroFirstCopy
