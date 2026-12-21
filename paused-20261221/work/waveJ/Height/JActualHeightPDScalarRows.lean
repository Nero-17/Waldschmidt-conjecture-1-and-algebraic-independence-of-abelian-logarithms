import JActualHeightPDHomology
namespace Q484.Crystal
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5500000

theorem actualPDScalarRows (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (F : Matrix (Fin 2) (Fin 2) R)
    (compat : ∀ n : ℕ,
      let S := R ⧸ J^(n+1)
      let A := H.map (Ideal.Quotient.mk (J^(n+1)))
      ∃ N : ℕ, ∃ P : TraceFrobAction (traceTransportPadicPD p S) N A A (p^1),
        ∀ i : Fin 2, (traceCurveExtension H S).map
          ((traceTransportBasis H).equiv (F i 0, F i 1)) =
          P.cover.homologyMap P.start P.stop ((traceTransportBasis A).equiv
            (if i = 0 then (1,0) else (0,1)))) :
    F = c.matrix hv := by
  funext i
  apply IsHausdorff.funext' J
  intro n j
  cases n with
  | zero => exact Ideal.Quotient.eq.mpr (by simp)
  | succ n =>
    obtain ⟨N,P,h⟩ := compat n
    have eq := (h i).trans (actualCompletePDRows H hv c n N P i)
    rw [trace_transport_basis_scalar H (R ⧸ J^(n+1)) (F i 0, F i 1)] at eq
    have he := (traceTransportBasis (H.map (algebraMap R (R ⧸ J^(n+1))))).equiv.injective eq
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
end Q484.Crystal
