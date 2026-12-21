import JQAppAvoid
import JSAppCommon

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

open Q484.Stopping Real
theorem rectangularInitialCommonThreshold {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I), ∃ z : ℕ → ℤ,
      (∀ (b : ℂ), b.im ≠ 0 → ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
        (∃ t₀ : ℕ, ∀ t ≥ t₀, ((∀ (N : ℕ) [NeZero (m t)] [NeZero N] (hm : m t ∣ N),
          N ≤ (m t)^d →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          let S := rectSubgroup hm H
          (∀ x, x ∈ rectLattice H ↔
            ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
          (rectLattice H).map (rectReduce N) = rectSpace H N ∧
          S.index = m t ∧ (S ⊔ (rectLattice H).map (rectReduce N)).index = m t ∧
          (∀ z : ℂ, let v := sepZ (2*Real.pi*Complex.I) z -
              ((z^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1
            (fun k : (Fin 3 × Fin 3) => v k.1 k.2) ∈ Submodule.span ℂ
              (Set.range fun j k => (rectFive H j k : ℂ))) ∧
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
          (∀ shift : ℝ, shift ≤ 1/50 →
            ((2:ℝ) ^ Real.sqrt (log (m t) / log 2)) ^ ((1:ℝ)/4 + shift) *
              (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤
              ((S ⊔ (rectLattice H).map (rectReduce N)).index : ℝ)) ∧
          (∀ [Fintype S],
            let A := sampleJets (latticePair S)
              (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m t)
            ∃ T : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin (m t)) ℂ,
              T * A = 1 ∧ A * T = 1 ∧
              ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))) ∧
              ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))))) ∧
          0 ≤ z t ∧ z t < (m t : ℤ)) ∧ ∀ i ∈ s,
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          ¬ Nonempty (SublatticeSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (EqualSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (FWSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (FWDistanceTest (κ i) (m t) (z t) H))) ∧
        ∀ i ∈ s, ∀ (q : ∀ t, SmallNode (κ i) (m t) (z t)
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))
          (D : ℕ → ℝ),
          (∀ᶠ t in atTop, 1 < D t) →
          (∀ᶠ t in atTop, D t ≤
            (((q t).S.map (q t).g.toAddMonoidHom ⊔ (q t).T).index : ℝ)) →
          ¬ ((fun t => log ((q t).B : ℝ)) =o[atTop] (fun t => log (D t))) := by
  obtain ⟨m, hm, hcop, hrect, hall⟩ := rectangularInitialFiniteObstructions hp
  refine ⟨m, hm, hcop, ?_⟩
  intro I κ _ _ s
  obtain ⟨z, hz, hscale⟩ := hall I κ s
  refine ⟨z, ?_, hscale⟩
  intro b hb d
  obtain ⟨K, hK, hN⟩ := hrect b hb d
  refine ⟨K, hK, eventually_atTop.1 ?_⟩
  exact commonFiniteThreshold s
    (hN.and (hz.mono fun _ ht => ⟨ht.1, ht.2.1⟩))
    (fun i hi => hz.mono fun _ ht => ht.2.2 i hi)

#print axioms rectangularInitialCommonThreshold
end Q484.Unnumbered20
