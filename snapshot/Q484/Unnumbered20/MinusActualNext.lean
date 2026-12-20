import Q484.Unnumbered.AppACommonFinalN6
import Q484.Unnumbered20.MinusLog
namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Filter Asymptotics Real
open Module
open scoped Classical
local notation "Idx" => Fin 3 × Fin 3

set_option maxHeartbeats 1200000 in
theorem minusActualNext {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      (∀ n : ℕ, 0 < n → ∃ b : ℂ, Complex.exp b = (-2 : ℂ)^n ∧ b.im ≠ 0 ∧ ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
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
      ((∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) ∧
        ∀ t, ∀ z ∈ grid t, ∀ {n N : ℕ} (B : ℝ) (hB : 0 ≤ B) [NeZero N] (e : Option κ ≃ Idx) (he : e none = (0,0))
    (W : Submodule ℚ (Idx → ℚ)) (v : Module.Basis (Fin (n+1)) ℤ (lattice W))
    (hb : ∀ i, ‖(v i).val‖ ≤ B)
    (S : AddSubgroup (Idx → ZMod N)) [Fintype S] (hm : S.index = (m t)) (b : ℂ)
    (U : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin (m t)) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Idx => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m t) = 1)
    (g : (Idx → ZMod N) ≃+ (Idx → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index)
    (hp : B^(n+1) ≤ ((S.map g.toAddMonoidHom ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ))
    (hd : let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m t) / Real.log 2)⌋₊ - 1
      Metric.infDist (WithLp.toLp 2 (fun i : Idx => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2))
        (complexSpace W : Set _) ≤ 1 / 2^(m t)) , z ∈ (grid t).filter (appASamplePass κ (m t)))) ∧
      ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
    ∀ᶠ a in atTop, ∀ (E G κ : Type) [AddCommGroup E] [AddCommGroup G]
      [Fintype κ], Fintype.card κ = 9 → ∀ (n : ℕ)
      (_ : Basis (Fin n) ℤ E) (T : AddSubgroup E) (t : Basis (Fin n) ℤ T)
      (x : E →ₗ[ℤ] (κ → ℤ)),
      LinearIndependent ℂ (fun i => integralForm ℂ (x (t i))) →
      ∀ (f : E →+ G) (S : AddSubgroup G), (S ⊔ f.range).index = 1 →
      ∀ B : ℝ, 0 < B → (∀ i j, |(x (t i) j : ℝ)| ≤ B) →
      ((S ⊔ T.map f).index : ℝ) < r a * B^n := by
  obtain ⟨m, hm, hc, rect, rest⟩ := appA_common_finalN6 hp
  refine ⟨m, hm, hc, ?_, rest⟩
  intro n hn
  obtain ⟨b, he, hb⟩ := Q484.Unnumbered20.minusLog n hn
  exact ⟨b, he, hb, rect b hb⟩

#print axioms minusActualNext
end Q484.Tensor
