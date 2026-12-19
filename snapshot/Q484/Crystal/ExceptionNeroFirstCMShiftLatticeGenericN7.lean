import Q484.Crystal.ExceptionNeroFirstCMShiftFormsBackN7
import Q484.Crystal.TraceTransportRowMatrix
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLatticeGenericN7 {R H B C T : Type}
    [CommRing R] [AddCommGroup H] [Module R H]
    [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    {L M J : Type*} (F : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
    (basis : (R × R) ≃ₗ[R] (kahlerChartSquare R B C T).H1)
    (A : Matrix (Fin 2) (Fin 2) R) (U : Module.End R H) :
    let Y := kahlerChartSquare R B C T
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := basis.trans c.symm
    (∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles i j z)) →
    A = traceTransportRowMatrix (b₀.symm.toLinearMap.comp (U.comp b₀.toLinearMap)) →
    ∀ (P : PDCoordinate R B) (Q : PDCoordinate R C) (S : PDCoordinate R T),
    let b := basis.trans (pdChartEquiv P Q S).symm
    ∃ u : Module.End R (pdChartSquare P Q S).H1,
      (∀ z : LinearMap.ker (pdChartSquare P Q S).next, ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
        ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) =
          F.oneMap i j ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2) ∧
        u (firstPDMk (pdChartSquare P Q S) z) = firstPDMk (pdChartSquare P Q S) w) ∧
      A = traceTransportRowMatrix (b.symm.toLinearMap.comp (u.comp b.toLinearMap)) := by
  intro Y c b₀ act rows P Q S b
  let E := pdChartEquiv P Q S
  let g := E.trans c.symm
  let u := g.symm.toLinearMap.comp (U.comp g.toLinearMap)
  refine ⟨u,?_,?_⟩
  · intro z
    obtain ⟨v,hv,he⟩ := ChartSquare.compare_mk (pdChartComparison P Q S) z
    obtain ⟨w,hw,ew⟩ := firstCMFormsBack P Q S (F.cycles i j v)
    refine ⟨w,?_,?_⟩
    · change ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) = F.oneMap i j v.val at hw
      rw [hv] at hw
      exact hw
    · apply E.injective
      change E (E.symm (c (U (c.symm (E (firstPDMk (pdChartSquare P Q S) z)))))) =
        E (firstPDMk (pdChartSquare P Q S) w)
      have ev : E (firstPDMk (pdChartSquare P Q S) z) = firstPDMk Y v := he
      exact (E.apply_symm_apply _).trans
        ((congrArg (fun t : Y.H1 => c (U (c.symm t))) ev).trans
          ((act v).trans ew.symm))
  · rw [rows]
    apply congrArg traceTransportRowMatrix
    apply LinearMap.ext
    intro x
    have eb (y : R × R) : g (b y) = b₀ y := by
      change c.symm (E (E.symm (basis y))) = c.symm (basis y)
      exact congrArg c.symm (E.apply_symm_apply (basis y))
    change b₀.symm (U (b₀ x)) = b.symm (g.symm (U (g (b x))))
    apply b₀.injective
    exact (b₀.apply_symm_apply (U (b₀ x))).trans
      ((congrArg U (eb x).symm).trans
        ((g.apply_symm_apply (U (g (b x)))).symm.trans
          ((congrArg g (b.apply_symm_apply (g.symm (U (g (b x)))))).symm.trans
            (eb (b.symm (g.symm (U (g (b x)))))))))

#print axioms firstCMShiftLatticeGenericN7
end Q484.Crystal.NeroFirstCopy
