import JWAppCommon
import JSAppCommon

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

open Q484.Stopping Real
theorem rectangularDivisibleLevel {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I), ∃ z : ℕ → ℤ,
      (∀ (J : Type) (b : J → ℂ), (∀ j, (b j).im ≠ 0) → ∃ K : J → ℝ, (∀ j, 0 < K j) ∧
        (∀ r : Finset J, ∀ q : ℕ, 0 < q → ∀ B : ℕ, ∃ t N : ℕ, B < t ∧ B < N ∧ q ∣ N ∧
          0 < m t ∧ m t ∣ N ∧ N ≤ (m t)^2 ∧ ∀ j ∈ r,
          ((∀ [NeZero (m t)] [NeZero N] (hm : m t ∣ N),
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
              (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) (b j) i.1 i.2)) (m t)
            ∃ T : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin (m t)) ℂ,
              T * A = 1 ∧ A * T = 1 ∧
              ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
                Real.exp (K j * (m t * log (m t))) ∧
              ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤
                Real.exp (K j * (m t * log (m t))))) ∧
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
  obtain ⟨m, hm, hcop, hall⟩ := rectangularFiniteParameterThreshold hp
  refine ⟨m, hm, hcop, ?_⟩
  intro I κ _ _ s
  obtain ⟨z, hrect, hscale⟩ := hall I κ s
  refine ⟨z, ?_, hscale⟩
  intro J b hb
  obtain ⟨K, hK, h⟩ := hrect J b (fun _ => 2) hb
  refine ⟨K, hK, ?_⟩
  intro r q hq B
  obtain ⟨t₀, ht₀⟩ := h r
  obtain ⟨t, ht, htB, hlarge⟩ := ((eventually_ge_atTop t₀).and
    ((eventually_gt_atTop B).and (hm.eventually
      (eventually_gt_atTop ((max q B : ℕ) : ℝ))))).exists
  have hmt : max q B < m t := by exact_mod_cast hlarge
  have hq' : q ≤ m t := (le_max_left q B).trans hmt.le
  have hB : B < m t := lt_of_le_of_lt (le_max_right q B) hmt
  have hle : m t * q ≤ (m t)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ hq'
  refine ⟨t, m t * q, htB, lt_of_lt_of_le hB (Nat.le_mul_of_pos_right _ hq),
    dvd_mul_left _ _, lt_of_lt_of_le hq hq', dvd_mul_right _ _, hle, ?_⟩
  intro j hj
  have ha := ht₀ t ht j hj
  refine ⟨⟨?_, ha.1.2⟩, ha.2⟩
  intro _ _ hd
  exact ha.1.1 (m t * q) hd hle

#print axioms rectangularDivisibleLevel
end Q484.Unnumbered20

