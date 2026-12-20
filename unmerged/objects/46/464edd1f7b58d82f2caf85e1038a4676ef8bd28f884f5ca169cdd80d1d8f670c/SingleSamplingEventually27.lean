import Q484.SignedFull.SingleSamplingLower26
namespace Q484.HeightGrid
open Q484.Signed Q484.NodeVary Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare Filter Module
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem singleSamplingEventually27 {d : ℕ} (ix : Fin d ≃ SingleCol I J)
    (r : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    {b dim : ℕ} (hb : 0 < b) (j seq q : ℕ → ℕ) (prime : ℕ)
    (hj : ∀ᶠ t in atTop, j t < dim) :
    let w := markNormalized row col e n U v z 0 0
    let x := selectTensor ℂ (2*r) (pureCoordinates (2*r) w)
    let forms := fun t => stageForms (symmetryForms (SingleCol I J) (2*r)) x
      (cutoff b t) (stageError dim (level b dim t)) (j t)
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    let pool := scaledPool b j
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt scalar x (forms t) (pool t) prime (2*r) (stageSize dim (level b dim t) (j t)) (q t)) →
    ∀ᶠ t in atTop,
      let N := seq t^(2*r)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
      letI : ∀ p : ↥(pool t), Fact p.val.Prime := fun p => ⟨(Finset.mem_filter.mp p.property).2⟩
      ∀ [NeZero N] (hq : q t ∣ N) (hd : ∀ p : ↥(pool t), p.val ∣ N)
        (B : ∀ p : ↥(pool t), Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I J) → ZMod p.val)),
        (∀ p : ↥(pool t), IsCompl (reducedEquationLattice p.val (forms t)) (B p)) →
        let S := samplingSubgroup scalar (pool t) hq hd B
        let S' := S.map (permute idx N).toAddMonoidHom
        S'.index = seq t ∧
        ∀ (γ : CoordinateAut (Fin (2*r) → Fin d) N)
          (V : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
          finrank ℚ V < finrank ℚ (equationSpace ℚ (forms t)) →
          degree b t (j t) ≤ (S'.map γ.toAddEquiv.toAddMonoidHom ⊔
            (rationalLattice V).toAddSubgroup.map (reduceIntegral N)).index := by
  intro w x forms scalar pool sample
  filter_upwards [sample, singleSamplingDegree26 hb hj] with t ht hD
  intro N idx nz hq hd B h
  letI : ∀ p : ↥(pool t), Fact p.val.Prime := fun p => ⟨(Finset.mem_filter.mp p.property).2⟩
  exact singleSamplingLower26 ix r row col e n U v z (cutoff b t) (stageError dim (level b dim t))
    (j t) (stageSize dim (level b dim t) (j t)) (pool t) (degree b t (j t)) hD prime (q t)
    (seq t) ht.1 ht.2 hq hd B h
#print axioms singleSamplingEventually27
end Q484.HeightGrid

