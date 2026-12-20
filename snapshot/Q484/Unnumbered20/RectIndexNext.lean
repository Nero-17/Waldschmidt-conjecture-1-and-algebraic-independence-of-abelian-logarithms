import Q484.Unnumbered.AppAComplexJoinN6
namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Filter Asymptotics Real
open scoped Classical
local notation "Idx" => Fin 3 × Fin 3
local notation "RestIdx" => {i : Fin 3 × Fin 3 // i ≠ (0,0)}

def rectIndexNext : Option RestIdx ≃ Idx where
  toFun
    | none => (0,0)
    | some i => i.val
  invFun i := if h : i = (0,0) then none else some ⟨i,h⟩
  left_inv := by
    rintro (_ | ⟨i,hi⟩)
    · simp
    · simp [hi]
  right_inv := by
    intro i
    by_cases h : i = (0,0)
    · subst i
      simp
    · simp [h]

set_option maxHeartbeats 1200000 in
theorem rectIndexActualNext {p : ℕ} (hp : p.Prime) :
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
      (∀ (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (fun t => ((grid t).filter (appASamplePass RestIdx (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) ∧
        ∀ t, ∀ z ∈ grid t, ∀ {n N : ℕ} (B : ℝ) (hB : 0 ≤ B) [NeZero N] 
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
        (complexSpace W : Set _) ≤ 1 / 2^(m t)) , z ∈ (grid t).filter (appASamplePass RestIdx (m t))) := by
  obtain ⟨m,hm,hcop,hrect,hsmall⟩ := appA_complex_joinN6 hp
  refine ⟨m,hm,hcop,hrect,?_⟩
  intro D grid hg
  obtain ⟨hcard,hin⟩ := hsmall RestIdx D grid hg
  refine ⟨hcard,?_⟩
  intro t z hz n N B hB inst
  exact hin t z hz (n := n) (N := N) B hB rectIndexNext rfl

#print axioms rectIndexActualNext
end Q484.Tensor
