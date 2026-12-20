import Q484.HeightFull.ChosenSignedFourActualScaled
import Q484.HeightFull.Rank61SingleStage
namespace Q484.HeightGrid
open Q484.Signed Q484.NodeVary Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem singleSamplingIndex26 {d : ℕ} (ix : Fin d ≃ SingleCol I J)
    (r : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l : ℕ)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (prime q m : ℕ) :
    let w := markNormalized row col e n U v z 0 0
    let x := selectTensor ℂ (2*r) (pureCoordinates (2*r) w)
    let forms := stageForms (symmetryForms (SingleCol I J) (2*r)) x H ε j
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    m = sampledIndex forms pool q →
    ConditionedAt scalar x forms pool prime (2*r) l q →
    let N := m^(2*r)
    let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
    ∀ (hq : q ∣ N) (hd : ∀ p : ↥pool, p.val ∣ N)
      (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I J) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := samplingSubgroup scalar pool hq hd B
      (S.map (permute idx N).toAddMonoidHom).index = m := by
  intro w x forms scalar hm sample N idx hq hd B h S
  refine (S.index_map_equiv (permute idx N)).trans ?_
  obtain ⟨_,_,hs⟩ := sample.2.2.2.2.2.2
  unfold S
  clear S
  revert hq hd
  unfold N
  rw [hm]
  intro _ _
  exact (hs B h).1
#print axioms singleSamplingIndex26
end Q484.HeightGrid
