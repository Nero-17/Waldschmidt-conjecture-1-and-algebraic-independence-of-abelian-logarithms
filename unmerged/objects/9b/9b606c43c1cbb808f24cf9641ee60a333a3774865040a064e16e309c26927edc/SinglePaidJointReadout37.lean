import Q484.SignedFull.SinglePaidJointApply35
import Q484.SignedFull.SinglePaidOrbitCoeff36
import Q484.SignedFull.SingleJointRootFamily33
import Q484.SignedFull.SinglePaidRootApply34
import Q484.SignedFull.SinglePaidNormalized31
import Q484.SignedFull.SinglePoincarePaidApplyV7
import Q484.SignedFull.SinglePoincarePaidAtV7
import Q484.SignedFull.SinglePoincareNormalizedV7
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
theorem singlePaidJointReadout37 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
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
    ∀ (L : Type) [Field L] [Algebra L F] (β : F →ₐ[ℚ] ℂ)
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
        (∀ (γ : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ), (∀ a, σ a = β (γ a)) →
          ∀ x y, γ (chars σ (move x) (move y) : F) = (χ x y : F)) ∧
        (∀ (γ : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ), (∀ a, σ a = β (γ a)) →
          ∀ x y, σ (chars σ (move x) (move y) : F) = β (χ x y : F) ∧
            σ (chars β (move x) (move y) : F) = σ (χ x y : F) ∧
            σ (χ x y : F) = β (γ ζ) ^ (dotProduct x.toAdd y.toAdd).val) ∧
    (∀ (γ : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ), (∀ a, σ a = β (γ a)) →
      ∀ {A : Type} (s : Finset A) (coeff : A → F) (x y : A → Y),
        σ (∑ i ∈ s, coeff i * (chars β (move (x i)) (move (y i)) : F)) =
          ∑ i ∈ s, β (γ (coeff i)) *
            Complex.exp ((↑(changeRoot β (chosenRootAction root γ ((changeRoot β).symm 1))).val : ℂ) *
              (2 * Real.pi * Complex.I / ((m^k:ℕ):ℂ))) ^ (dotProduct (x i).toAdd (y i).toAdd).val) ∧
    singlePaidOrbitOutput35 row col U hU k m q pool hq hdiv forms scalar d F L β ζ χ := by
  intro w₁ forms scalar hm sample d F fld num root Y L fldL alg β ζ χ changeRoot hζ hv hz hr big hg move Y'
  obtain ⟨chars,base,act,orbit,paid⟩ :=
    singlePaidJointApply35 row col U hU k m q pool hq hdiv hk sign n v z H ε j l p
      hm sample d F root L β ζ χ changeRoot hζ hv hz hr hg
  refine ⟨chars,base,act,orbit,?_,paid⟩
  intro γ σ hσ A s coeff x y
  exact singlePaidOrbitCoeff36 β root ζ χ changeRoot hv hz hr move chars base γ σ hσ s coeff x y

#print axioms singlePaidJointReadout37
end Q484.CompareFull.Split