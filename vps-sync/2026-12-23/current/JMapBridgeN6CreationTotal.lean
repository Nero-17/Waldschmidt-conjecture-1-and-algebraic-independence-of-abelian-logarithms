import Mathlib

namespace Q484.PackSeven

/- N6Kodaira, TeX 854–859. At n6BlockHarmonicJet take Idx = ℕ and
blocks = V and use n6CreationTotal for approx. The actual raising maps
and vacuum space must give the filtration, its monotonicity, the raising
law and totality. Finiteness, stability via the geometric commutators,
curvature and the identification of closed sections remain separate. -/
theorem n6CreationTotal {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E →ₗ[ℝ] E) (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (raise : ∀ i n, ∀ v ∈ V n, A i v ∈ V (n+1))
    (total : Dense (↑(Submodule.span ℝ {y : E | ∃ (l : List I) (v : E),
      v ∈ V 0 ∧ l.foldr (fun i z => A i z) v = y}) : Set E)) :
    ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ v ∈ V n, ‖x - v‖ < ε := by
  have level (v : E) (hv : v ∈ V 0) (l : List I) :
      l.foldr (fun i z => A i z) v ∈ V l.length := by
    induction l with
    | nil => exact hv
    | cons i l ih => exact raise i l.length _ ih
  intro x ε hε
  obtain ⟨v,hv,near⟩ := Metric.mem_closure_iff.mp (total x) ε hε
  have finite : ∃ n, v ∈ V n := by
    refine Submodule.span_induction (p := fun y _ => ∃ n, y ∈ V n) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨l,u,hu,rfl⟩
      exact ⟨l.length,level u hu l⟩
    · exact ⟨0,(V 0).zero_mem⟩
    · rintro y z _ _ ⟨m,hy⟩ ⟨n,hz⟩
      exact ⟨max m n,(V (max m n)).add_mem
        (mono (le_max_left m n) hy) (mono (le_max_right m n) hz)⟩
    · rintro c y _ ⟨n,hy⟩
      exact ⟨n,(V n).smul_mem c hy⟩
  obtain ⟨n,hn⟩ := finite
  exact ⟨n,v,hn,by rwa [dist_eq_norm] at near⟩

#print axioms n6CreationTotal
end Q484.PackSeven
