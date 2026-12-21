import JActualAppNodeFamily
import JActualAppRoundedCharge
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 2300000

theorem actualProbeEvaluate29 {J : Type} (s d t L : ℕ) (U : ℝ)
    (C H : J → Type) [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ) (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (cost : J → ℕ → ℝ) (w γ : ℝ) (hb : 0 ≤ w - t*γ/2)
    (saving : ∀ v, (t : ℝ)*((∑ i : Fin (s+1), cost v i.val) + γ/2) ≤ w) :
    let K := (Fin (2*L+1) × Bool) × J
    let ev := fun (k : K) n => gaussianEval (if k.1.2 then gaussianPlus else gaussianMinus)
      n (laurentNodes L k.1.1)
    let T := fun (k : K) u i => (M k.2 u i).map (ev k (m k.2))
    let R := fun (k : K) => (right k.2).map (ev k (r k.2))
    let B := fun (k : K) => (left k.2).map (ev k (l k.2))
    ∃ (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ),
      ProbeNormal f.cost (extendedPosition s U) Q a ∧
      ((0 < a → ∀ k : K, Q.value (transferInput s d (C k.2) (H k.2))
        (chainFactor (T k) (R k) (B k) (.inr true)) ≤ exp (cost k.2 s * log 2 / a)) →
       (0 < a → ∀ (k : K) (j : Fin s), Q.value (transferInput s d (C k.2) (H k.2))
        (chainFactor (T k) (R k) (B k) (.inl j)) ≤ exp (cost k.2 j.rev.val * log 2 / a)) →
       ∀ k : K, f.cost (ChainSites s) (chainPosition s U) (siteBasis s d t)
         (chainOutput (T k) (R k) (B k)) ≤ w - t*γ/2) := by
  intro K ev T R B
  obtain ⟨Q,a,hn,applyAll⟩ := actualNodeFamily29 (s := s) (d := d) (t := t) U f hf
  refine ⟨Q,a,hn,?_⟩
  intro last step
  exact applyAll K (fun k => C k.2) (fun k => H k.2) T R B
    (fun k => cost k.2) w γ hb last step (fun k => saving k.2)
#print axioms actualProbeEvaluate29
end Q484.Spectral
