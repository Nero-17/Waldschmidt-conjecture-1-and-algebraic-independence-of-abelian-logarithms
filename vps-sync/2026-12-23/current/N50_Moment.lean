import N50_Gram
import N50_Expand
import N50_Capacity
import Q484.Spectral.LatticeRealizes
import Q484.Spectral.SweepChainMoment

namespace Q484.Spectral
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2400000

theorem n50_moment {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
    (E : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) (ε : ℝ)
    (he : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (draw : Ω → latticeDraw c seq),
      ∀ s : Finset (Fin m),
        Real.sqrt ((∑ w : Ω, frobeniusSq (latticeSweepValue c seq ord e E s (draw w))) /
          (Fintype.card Ω : ℝ)) ≤
          (2 : ℝ) ^ (n50Capacity P / 2) * ε ^ s.card * (1 + ε) ^ (m - s.card) := by
  obtain ⟨Ω, fin, ne, draw, chain⟩ := latticeRealizes c seq ord e E ε he
  letI := fin
  letI := ne
  refine ⟨Ω, fin, ne, draw, fun s => ?_⟩
  have hε : 0 ≤ ε := he ▸ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card Ω : ℝ))).mpr
  rw [mul_comm _ (Fintype.card Ω : ℝ)]
  exact (chain s).bound (n50_input_card P c).le

end Q484.Spectral
