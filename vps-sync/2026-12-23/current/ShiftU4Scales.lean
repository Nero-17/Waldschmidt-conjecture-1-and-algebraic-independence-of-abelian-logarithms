import Q484.Scales.Paper
import Q484.Scales.Conditioning
namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping
open scoped Topology Classical

theorem u4Scales {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {F : ℕ → Set (κ → ℤ)} {P : ℕ → Finset ℕ}
    {b d p k : ℕ} {j q : ℕ → ℕ} (hb : 0 < b) (hj : ∀ᶠ i in atTop, j i < d)
    (hs : ∀ᶠ i in atTop, ConditionedAt e x (F i) (P i) p k
      (stageSize d (level b d i) (j i)) (q i)) (a c : ℝ) :
    let m := fun i => sampledIndex (F i) (P i) (q i)
    let D := fun i => degree b i (j i)
    ((fun i => (auxU k (m i):ℝ)^c) =o[atTop] (fun i => smoothR (m i))) ∧
    ((fun i => smoothR (m i)^c) =o[atTop] (fun i => (D i:ℝ))) ∧
    Tendsto (fun i => Real.log (precision a (m i) (D i) * smoothR (m i)^c) /
      Real.log (m i:ℝ)) atTop (𝓝 1) := by
  intro m D
  have h : PaperScale m D := conditioned_scales hb hj hs
  refine ⟨?_,?_,h.precision_ratio a c⟩
  · simpa only [Real.rpow_one] using h.U_R k c (show (0:ℝ) < 1 by norm_num)
  · simpa only [Real.rpow_one] using h.R_D c (show (0:ℝ) < 1 by norm_num)
theorem u4Operator {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ} {p k n q : ℕ}
    (hs : ConditionedAt e h F P p k n q) :
    let m := sampledIndex F P q
    let N := m ^ k
    let H := Real.exp (((k:ℝ)+6+2*k*Fintype.card κ)*m*Real.log m)
    ∃ (hqN : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val),
      (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
      let S := samplingSubgroup e P hqN hd C
      S.index = m ∧ ¬ p ∣ m ∧ ∀ [NeZero N] [Fintype S],
        let A := sampleJets (latticePair S) (latticeNode h) m
        ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
          T * A = 1 ∧ A * T = 1 ∧
          ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ H ∧
          ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ H := by
  exact conditioned_operator hs
#print axioms u4Scales
#print axioms u4Operator
end Q484.Scales
