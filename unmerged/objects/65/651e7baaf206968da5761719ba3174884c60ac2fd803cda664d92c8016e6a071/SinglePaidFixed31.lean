import Q484.SignedFull.SinglePaidMaskedAt30
open Q484.Height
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
def singlePaidFixedAt31 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d₀ d k m : ℕ} [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (except₀ : Finset (Multiplicative (Fin d → ZMod (m^k)))) : Prop :=
    ∀ (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (q : ℕ) (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (forms : Set ((Fin k → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin k → SingleCol I (PairIndex I)),
    singlePaidMaskedAt30 row col U hU k m q pool hq hdiv forms scalar →
    ∀ {Vars : Type} [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {τ : F →+* ℂ}
    {χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (MvPolynomial Vars F)) (y : Vars → F)
    (param : MarkParam I (PairIndex I) → ℂ) (n₁ : ℂ) (hn : n₁ ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) 
    (ω : ℂ) (coeff : (Fin k → Col I (PairIndex I)) → ℂ)
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col param n₁ hn Ω U hU)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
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

theorem singlePaidFixed31 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d₀ d k m : ℕ} [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (except₀ : Finset (Multiplicative (Fin d → ZMod (m^k))))
    (count : except₀.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k)))) :
    singlePaidFixedAt31 (k:=k) (m:=m) (F:=F) ix single except₀ := by
  unfold singlePaidFixedAt31
  intro row col U hU q pool facts hq hdiv forms scalar paid Vars ne E D target power K Cside C g τ χ h₀ ζ
  intro rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w hw c s₀ hr8 hc T ht
  unfold singlePaidMaskedAt30 at paid
  exact paid (d:=d) (F:=F) (Vars:=Vars) (D:=D) (E:=E) (target:=target) (power:=power)
    (K:=K) (Cside:=Cside) (C:=C) (d₀:=d₀) (g:=g) (χ:=χ) (τ:=τ) (h₀:=h₀) (ζ:=ζ) (c:=c) (s₀:=s₀)
    ix single rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w hw hr8 hc T ht except₀ count

#print axioms singlePaidFixed31
end Q484.CompareFull.Split

