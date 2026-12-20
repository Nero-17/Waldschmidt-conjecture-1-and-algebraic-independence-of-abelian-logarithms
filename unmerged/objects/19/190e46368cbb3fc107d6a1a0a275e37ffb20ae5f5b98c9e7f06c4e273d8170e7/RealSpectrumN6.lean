import Q484.Perimeter.TwoRank
import Q484.Spectral.N6CanonicalFlux

namespace Q484.Unnumbered
open Q484.Spectral Q484.Perimeter Real
open scoped Classical

structure RealSpectrumN6 where
  value : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℝ → ℝ
  unit : ∀ d : ℕ, value (1 : Matrix (Fin d) (Fin d) ℝ) = d
  restrict : ∀ {d r : ℕ} (L : Matrix (Fin r) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin d) (Fin r) ℝ),
    value (L * C * R) ≤ value C

theorem RealSpectrumN6.agree (q : RealSpectrumN6) (Q : OrdinarySystem Bool)
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    q.value C = Q.value (fun _ => Fin d) (fun x => (C (x false) (x true) : ℂ)) := by
  rw [twoSite_rank]
  obtain ⟨U,V,W,R,hU,hW,hR⟩ := Q484.Rank.rankFactor C
  have upper := q.restrict U (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) V
  have lower := q.restrict W C R
  rw [Matrix.mul_one,hU,q.unit] at upper
  rw [hW,hR,q.unit] at lower
  exact le_antisymm upper lower

theorem realSpectrumSavingN6
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    {E : ℕ} {δ : ℝ} (C : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (save : C ≠ 0 → ∃ q : RealSpectrumN6,
      2 * (log (q.value C) / log 2) ≤ 2 * (E : ℝ) - δ * E / 2) :
    ∃ Q : OrdinarySystem Bool, C ≠ 0 →
      2 * (log (Q.value (fun _ => Fin (2^E))
        (fun x => (C (x false) (x true) : ℂ))) / log 2) ≤ 2 * (E : ℝ) - δ * E / 2 := by
  obtain ⟨T,hT,f,hf⟩ := flat
  obtain ⟨Q,_⟩ := hT.1.normal Bool (fun _ => f (0,0))
  refine ⟨Q,fun hn => ?_⟩
  obtain ⟨q,hq⟩ := save hn
  rw [← q.agree Q C]
  exact hq

#print axioms RealSpectrumN6.agree
#print axioms realSpectrumSavingN6
end Q484.Unnumbered
