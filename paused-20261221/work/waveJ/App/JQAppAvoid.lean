import JMAppFinite

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

open Q484.Stopping Real
theorem rectangularInitialFiniteObstructions {p : ℕ} (hp : p.Prime) :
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
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I), ∃ z : ℕ → ℤ,
        (∀ᶠ t in atTop, 0 ≤ z t ∧ z t < (m t : ℤ) ∧ ∀ i ∈ s,
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          ¬ Nonempty (SublatticeSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (EqualSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (FWSideTest (κ i) (m t) (z t) H) ∧
          ¬ Nonempty (FWDistanceTest (κ i) (m t) (z t) H)) ∧
        ∀ i ∈ s, ∀ (q : ∀ t, SmallNode (κ i) (m t) (z t)
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))
          (D : ℕ → ℝ),
          (∀ᶠ t in atTop, 1 < D t) →
          (∀ᶠ t in atTop, D t ≤
            (((q t).S.map (q t).g.toAddMonoidHom ⊔ (q t).T).index : ℝ)) →
          ¬ ((fun t => log ((q t).B : ℝ)) =o[atTop] (fun t => log (D t))) := by
  obtain ⟨m, hm, hcop, hrect, hall⟩ := rectangularFiniteGridAvoid hp
  refine ⟨m, hm, hcop, hrect, ?_⟩
  intro I κ _ _ s
  obtain ⟨z, hz⟩ := hall I κ s 1 (fun t => initialIntegerGrid (m t))
    (Eventually.of_forall fun _ _ h => (initialIntegerGrid_bounds h).2.2)
    1 one_pos (Eventually.of_forall fun t => by simp [initialIntegerGrid_card])
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hz] with t ht
    have hb := initialIntegerGrid_bounds ht.1
    refine ⟨hb.1, hb.2.1, ?_⟩
    intro i hi
    have hnot := ht.2 i hi
    exact ⟨fun h => hnot (Or.inl h),
      fun h => hnot (Or.inr (Or.inl h)),
      fun h => hnot (Or.inr (Or.inr (Or.inl h))),
      fun h => hnot (Or.inr (Or.inr (Or.inr h)))⟩
  · intro i hi q D hD hd
    exact noSmallNodeScaleOnAvoidingSequence (κ := κ i) (m := m) (z := z)
      (hz.mono fun _ ht => ht.2 i hi) q hD hd

-- Coverage: Appendix A, lines 4976–4985 and 5058–5067. Same rectangular
-- sequence, one selected node per initial grid for each finite test family.
#print axioms rectangularInitialFiniteObstructions
end Q484.Unnumbered20
