import Q484.SignedFull.SinglePaidJointApply35
import Q484.SignedFull.SingleRootFamily44
import Q484.SignedFull.SinglePaidPullSampling28
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singleRootApply45 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (k m q : ℕ) [inst : NeZero (m^k)] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (hk : 0 < k) (sign n : ℂ) (v : I → ℂ × ℂ) (z : PairIndex I → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l p : ℕ) :
    let w := markNormalized row col sign n U v z 0 0
    let forms := singlePullForms28 k (stageForms (symmetryForms (Col I (PairIndex I)) k)
      (pureCoordinates k w) H ε j)
    let scalar := fun _ : Fin k => (Sum.inl () : SingleCol I (PairIndex I))
    m = sampledIndex forms pool q →
    ConditionedAt scalar (selectTensor ℂ k (pureCoordinates k w)) forms pool p k l q →
    ∀ (d : ℕ) (F : Type) [Field F] [NumberField F]
      (root : ZMod (m^k) ≃+ killedBy (m^k) (Additive Fˣ)),
    let Y := Multiplicative (Fin d → ZMod (m^k))
    ∀ (L : Type) [Field L] [NumberField L] [Algebra L ℂ] [Algebra L F] [FiniteDimensional L F] [IsGalois L F]
      (β : F →ₐ[ℚ] ℂ) (hβ : ∀ a : L, β (algebraMap L F a) = algebraMap L ℂ a)
      (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod (m^k) ≃+ ZMod (m^k))),
      β ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
      (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ((root ((changeRoot β).symm 1)).val.toMul : F) = ζ →
      (∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
        Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / ((m^k:ℕ):ℂ)))) →
      let big := stageForms (symmetryForms (Col I (PairIndex I)) k) (pureCoordinates k w) H ε j
      ∀ (hg : m = sampledIndex big pool q),
      let move := fun x : Y => Multiplicative.ofAdd
        (singleZModCast30 (congrArg (fun i : ℕ => i ^ k) hg) ∘ x.toAdd)
      let Y' := Multiplicative (Fin d → ZMod (sampledIndex big pool q ^ k))
      ∃ chars : (F →ₐ[ℚ] ℂ) → Y' → Y' →* Fˣ,
        (∀ x y, chars β (move x) (move y) = χ x y) ∧
        (∀ σ : F →ₐ[ℚ] ℂ, (∀ a : L, σ (algebraMap L F a) = algebraMap L ℂ a) →
          ∃ γ : F ≃ₐ[L] F, (∀ a, σ a = β (γ a)) ∧
            (∀ x y, γ (chars σ (move x) (move y) : F) = (χ x y : F)) ∧
            ∀ x y, σ (chars σ (move x) (move y) : F) = β (χ x y : F) ∧
              σ (chars β (move x) (move y) : F) = σ (χ x y : F) ∧
              σ (χ x y : F) = β (γ ζ) ^ (dotProduct x.toAdd y.toAdd).val) ∧
        singlePaidOrbitOutput35 row col U hU k m q pool hq hdiv forms scalar d F L β ζ χ := by
  intro w₁ forms scalar hm sample d F fld num root Y L _ _ _ _ _ _ β hβ ζ χ changeRoot hζ hv hz hr big hg move Y'
  obtain ⟨chars,base,act,values,paid⟩ :=
    singlePaidJointApply35 row col U hU k m q pool hq hdiv hk sign n v z H ε j l p
      hm sample d F root L β ζ χ changeRoot hζ hv hz hr hg
  refine ⟨chars,base,?_,paid⟩
  intro σ hσ
  obtain ⟨γ,hγ⟩ := singleRootFiber43 (L:=L) β σ hβ hσ
  exact ⟨γ,hγ,act γ σ hγ,values γ σ hγ⟩

#print axioms singleRootApply45
end Q484.CompareFull.Split