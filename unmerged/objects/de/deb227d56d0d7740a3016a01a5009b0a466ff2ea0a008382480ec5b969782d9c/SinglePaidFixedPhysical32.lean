import Q484.SignedFull.SinglePaidFixed31
import Q484.SignedFull.SinglePhysicalSource28
import Q484.SignedFull.SinglePoincarePaidApplyV7
import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SinglePaidPullSampling28
open Q484.Height Q484.Signed.Direct Q484.Height.MarkedProjection Q484.HeightDisk Q484.Arch Q484.ChartPhysical
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
def singlePaidFixedPhysicalAt32 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (r₀ m q : ℕ) [inst : NeZero (m^(2*r₀))] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^(2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ m^(2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    {d₀ d : ℕ} {F : Type} [Field F] [NumberField F]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (except₀ : Finset (Multiplicative (Fin d → ZMod (m^(2*r₀))))) : Prop :=
    let k := 2*r₀
    let Vars := MarkParam I (PairIndex I)
    ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {τ : F →+* ℂ}
    {χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ}
    {ζ : F}
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (MvPolynomial Vars F))
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    (grid : ℕ) (x : Vars → Fin grid) (n₁ : ℂ) (hn : n₁ ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
    let y := fun i => gridNode F (x i)
    let param := fullPoint a (some x)
    let ω := (2 * Real.pi * Complex.I : ℂ)
    let coeff := fun j => τ (MvPolynomial.eval y (coefficients row col r₀ f a F j))
    let w := fun i : Fin k → Fin d => coefficients row col r₀ f a F (selectCol ∘ single ∘ i)
    let h₀ := fun i => MvPolynomial.eval y (w i)
    ∀
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col param n₁ hn Ω U hU)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))

    {c s₀ : ℕ} (hr8 : 8 ≤ smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(s₀:ℝ))),
    let deleted := Fintype.card (JetIndex d (jetOrder m)) *
      (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
    ∀
    (lift : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (hl : ∀ r u, ((lift r u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hD : D ≤ ∏ l ∈ pool, l),
    ∀ (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin k → SingleCol I (PairIndex I)) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := (samplingSubgroup scalar pool hq hdiv B).map
        (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) single) (m^k)).toAddMonoidHom
      ∀ (V : Submodule ℚ ((Fin k → Fin d) → ℚ)),
      Module.finrank ℚ V < Module.finrank ℚ (equationSpace ℚ forms) →
      ∀ {b : ℝ}, V ≠ ⊥ → ∀ {height : ℕ}, (2:ℝ)^height ≤ b →
    (∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice V),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ))) →
    (Metric.infDist (WithLp.toLp 2 ((ω^k) • (fun u : Fin k → Fin d =>
      tensorAction k (markedIncrementMatrix row col param n₁ hn Ω U hU) coeff (selectCol ∘ single ∘ u))))
      (complexSpace V : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    Function.Injective χ → S.index = m ∧
    singlePaidMaskedConclusion30 (k:=k) (m:=m) (d:=d) S sh except₀ op y T lift w χ ζ τ D E target power K Cside C b

theorem singlePaidFixedPhysical32 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (r₀ m q : ℕ) [inst : NeZero (m^(2*r₀))] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^(2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ m^(2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    {d₀ d : ℕ} {F : Type} [Field F] [NumberField F]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (except₀ : Finset (Multiplicative (Fin d → ZMod (m^(2*r₀)))))
    (fixed : singlePaidFixedAt31 (k:=2*r₀) (m:=m) (F:=F) ix single except₀)
    (paid : singlePaidMaskedAt30 row col U hU (2*r₀) m q pool hq hdiv forms scalar) :
    singlePaidFixedPhysicalAt32 (F:=F) row col U hU r₀ m q pool hq hdiv forms scalar ix single except₀ := by
  unfold singlePaidFixedPhysicalAt32
  intro k Vars ne E D target power K Cside C g τ χ ζ rr cc ff hf sh hs hv op
  intro f a grid x n₁ hn Ω y param ω coeff w h₀ model c s₀ hr8 hc T ht
  unfold singlePaidFixedAt31 at fixed
  exact @fixed row col U hU q pool facts hq hdiv forms scalar paid
    Vars ne E D target power K Cside C g τ χ h₀ ζ
    rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w (fun _ => rfl)
    c s₀ hr8 hc T ht

#print axioms singlePaidFixedPhysical32
end Q484.CompareFull.Split


