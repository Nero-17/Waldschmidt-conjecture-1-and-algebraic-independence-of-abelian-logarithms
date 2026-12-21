import Q484.Katz.Entry76Separation
import Q484.Katz.CM

namespace Q484.Katz

variable {K : Type} [NormedField K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- The exceptional-pair input of entry76_actual from transport of the
Gaussian generator alone. The finite kernel comes from the actual chart. -/
theorem entry76_exceptional_of_transport
    {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hw : w ^ 2 = -3)
    (span : ∀ x : L, ∃ a b : ℚ,
      x = algebraMap ℚ L a + algebraMap ℚ L b * w)
    (transport : ∀ (W U : WeierstrassCurve K) [W.IsElliptic] [U.IsElliptic],
      (W.j = 0 ∧ U.j = 1728 ∨ W.j = 1728 ∧ U.j = 0) →
      ∀ (f : W.toAffine.Point →+ U.toAffine.Point) (D : Set W.toAffine.Point),
        isogenyChart W U f D → {x | f x = 0}.Finite → ∃ i : L, i ^ 2 = -1) :
    ¬ geometricIsogeny (0 : K) 1728 ∧ ¬ geometricIsogeny (1728 : K) 0 := by
  have exclude (j k : K) (pair : j = 0 ∧ k = 1728 ∨ j = 1728 ∧ k = 0) :
      ¬ geometricIsogeny j k := by
    rintro ⟨W, U, hW, hU, rfl, rfl, f, D, _, chart⟩
    letI := hW
    letI := hU
    obtain ⟨i, hi⟩ := transport W U pair f D chart chart.cover.1
    exact eisenstein_sq_ne_neg_one w hw span i hi
  exact ⟨exclude 0 1728 (.inl ⟨rfl, rfl⟩), exclude 1728 0 (.inr ⟨rfl, rfl⟩)⟩

#print axioms entry76_exceptional_of_transport
end Q484.Katz
