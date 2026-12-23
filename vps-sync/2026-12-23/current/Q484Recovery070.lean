import JActualAppNodeNonzero
import JActualAppNodePositive
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2000000

theorem chainNodeLog070 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (Q : OrdinarySystem (ExtendedSites s))
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (last : Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) 
    (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ) (hn : ProbeNormal f.cost y Q a) :
    let V := chainOutput (t := t) M R L
    let v := Q.value (extendedBasis s d t) (extendTensor V)
    (extendTensor V ≠ 0 ↔ V ≠ 0) ∧
    ((V = 0 ∧ v = 0) ∨
      (V ≠ 0 ∧ 0 < v ∧
        f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V =
          a * (log v / log 2) ∧ a * (log v / log 2) ≤ w - t * γ / 2)) := by
  intro V v
  obtain ⟨he,hzero⟩ := actualNodeNonzero29 Q V
  refine ⟨he,?_⟩
  by_cases hv : V = 0
  · exact Or.inl ⟨hv,hzero.mpr hv⟩
  have hp : 0 < v := zero_lt_one.trans_le
    (ordinary_one_le (extendTensor V) (he.mpr hv)
      (Q.value (extendedBasis s d t)) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit)
  have hplace := actualChainPlaced29 f y Q a hn V hv
  refine Or.inr ⟨hv,hp,hplace,?_⟩
  exact hplace.ge.trans
    (actualNodePositive29 (t := t) M R L Q cost a w γ ha last step saving f y hn hv)
end Q484.Spectral
