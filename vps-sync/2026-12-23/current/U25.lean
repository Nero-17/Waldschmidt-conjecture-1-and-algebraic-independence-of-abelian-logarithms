import U25_Interp
import U25_Budget

namespace Q484.Tensor.U25
open Filter Q484.Stopping
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 3000000

/-- One operator constant works for all sufficiently large layers and every
polynomially bounded multiple. The subgroup, five columns and inverse are
chosen before the sample parameter varies. -/
theorem rectangular (b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] {N : ℕ} [NeZero N]
      (hm : m ∣ N) [Fintype (rectSubgroup hm (height m))], N ≤ m^d →
      let H := height m
      let S := rectSubgroup hm H
      let L := rectLattice H
      let A := sampleJets (latticePair S) (latticeNode (fun a : Idx => node b a.1 a.2)) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧
        ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) ∧
        ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) ∧
        1 ≤ H ∧ 0 < scale m ∧
        (∀ x, x ∈ S ↔ ZMod.castHom hm (ZMod m) (x (1,1) - (H : ZMod N) * x (1,2)) = 0) ∧
        S.index = m ∧ L.map (rectReduce N) = rectSpace H N ∧
        (S ⊔ L.map (rectReduce N)).index = m ∧
        (∀ x, x ∈ L ↔ ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
        (∀ x : Idx → ℤ, ∀ a : ℤ, a ≠ 0 → a • x ∈ L → x ∈ L) ∧
        (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
        scale m ^ ((1 : ℝ) / 4 + 2 * (1 / (100 * 9 * 2)) * 2 * 5) *
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤ ((S ⊔ L.map (rectReduce N)).index : ℝ) ∧
        ∀ z : ℂ, (sample m z).transpose = sample m z ∧
          sample m z 1 1 = (H : ℂ) * sample m z 1 2 ∧
          (fun k : Idx => sample m z k.1 k.2) ∈
            Submodule.span ℂ (Set.range fun j k => (rectFive H j k : ℂ)) := by
  obtain ⟨C,hC,op⟩ := interp b hb d
  refine ⟨C,hC,?_⟩
  have ltend : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [budget, ltend.eventually (eventually_ge_atTop 1)] with m pay hl
  intro _ N _ hm _ hN H S L A
  obtain ⟨T,left,right,forward,reverse⟩ := op hm hl hN
  obtain ⟨hH,cost,bound⟩ := pay N hm
  obtain ⟨basis,red,index,join,span,_⟩ := lattice hm
  obtain ⟨hs,subgroup,sym,_⟩ := setup hm
  exact ⟨T,left,right,forward,reverse,hH,hs,subgroup,index,red,join,basis,saturated m,
    cost,bound,fun z => ⟨(sym z).1,(sym z).2,span z⟩⟩

#print axioms rectangular
end Q484.Tensor.U25
