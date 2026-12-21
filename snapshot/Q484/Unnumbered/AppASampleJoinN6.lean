import Q484.Unnumbered.AppACommonN6
import Q484.Unnumbered.RectLatticeBudget
import Q484.Unnumbered.RectOperator

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics Real
open scoped Classical
local notation "Idx" => Fin 3 × Fin 3

def appASamplePass (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z : ℤ) : Prop :=
  let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1
  Nonempty (SublatticeSideTest κ m z H) ∨ Nonempty (EqualSideTest κ m z H) ∨
  Nonempty (FWSideTest κ m z H) ∨ Nonempty (FWDistanceTest κ m z H)

theorem appA_sample_join {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      (∀ (b : ℂ), b.im ≠ 0 → ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
        ∀ᶠ t in atTop, ∀ (N : ℕ) [NeZero (m t)] [NeZero N] (hm : m t ∣ N),
          N ≤ (m t)^d →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          let S := rectSubgroup hm H
          (∀ x, x ∈ rectLattice H ↔
            ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
          (rectLattice H).map (rectReduce N) = rectSpace H N ∧
          S.index = m t ∧ (S ⊔ (rectLattice H).map (rectReduce N)).index = m t ∧
          (∀ z : ℂ, let v := sepZ (2*Real.pi*Complex.I) z -
              ((z^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1
            (fun k : Idx => v k.1 k.2) ∈ Submodule.span ℂ
              (Set.range fun j k => (rectFive H j k : ℂ))) ∧
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
          (∀ shift : ℝ, shift ≤ 1/50 →
            ((2:ℝ) ^ Real.sqrt (log (m t) / log 2)) ^ ((1:ℝ)/4 + shift) *
              (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤
              ((S ⊔ (rectLattice H).map (rectReduce N)).index : ℝ)) ∧
          (∀ [Fintype S],
            let A := sampleJets (latticePair S)
              (latticeNode (fun i : Idx => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m t)
            ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin (m t)) ℂ,
              T * A = 1 ∧ A * T = 1 ∧
              ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))) ∧
              ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))))) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ))) := by
  obtain ⟨m,hm,hp',h⟩ := appA_common_exceptional hp
  refine ⟨m,hm,hp',?_,?_⟩
  · intro b hb d
    obtain ⟨K,hK,hA⟩ := rectOperator (2*Real.pi*Complex.I) b hb d
    refine ⟨K,hK,?_⟩
    have hl := Real.tendsto_log_atTop.comp hm
    filter_upwards [hl.eventually (eventually_ge_atTop (400 * log 2)),
      hl.eventually (eventually_ge_atTop 1)] with t ht ht'
    intro N _ _ hd hN H S
    have hlog : 400 ≤ log (m t) / log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ht
    obtain ⟨hbasis,hmap,hi,hj,hv,hcost,_⟩ :=
      rectLatticeBudget hd hlog (shift := 0) (by norm_num)
    refine ⟨hbasis,hmap,hi,hj,hv (2*Real.pi*Complex.I),hcost,?_,?_⟩
    · intro shift hshift
      exact (rectLatticeBudget hd hlog hshift).2.2.2.2.2.2
    · intro inst
      exact hA hd H ht' hN
  · intro κ _ _ D grid hg
    exact h κ D grid (fun t => appASamplePass κ (m t)) hg
      (Eventually.of_forall fun _ _ _ hx => hx)

#print axioms appA_sample_join
end Q484.Tensor
