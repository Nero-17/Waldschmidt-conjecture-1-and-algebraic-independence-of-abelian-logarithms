import Q484.SignedFull.SinglePaidMasked30
import Q484.SignedFull.SinglePaidFixed31
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
attribute [local irreducible] singlePoincarePaidAtV7 singlePaidMaskedAt30 ConditionedAt singlePullForms28 sampledIndex stageForms
set_option maxHeartbeats 6500000
def paidDownstreamAt {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d₀ d k m : ℕ} [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (except₀ : Finset (Multiplicative (Fin d → ZMod (m^k))))
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (q : ℕ) (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (forms : Set ((Fin k → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin k → SingleCol I (PairIndex I)) : Prop :=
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

theorem paidDownstream {I : Type} [ordI : LinearOrder I] [fi : Fintype I] [fp : Fintype (PairIndex I)]
    [fc : Fintype (Col I (PairIndex I))] [dc : DecidableEq (Col I (PairIndex I))]
    (r₀ : ℕ) (hr : 0 < r₀) (row col : (PairIndex I) → I) (sign n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : (PairIndex I) → ℂ) (hU : U.det ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d (markNormalized row col sign n U v z 0 0) (cutoff b t) (level b d t) (j t))
    (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    let h := pureCoordinates (2*r₀) (markNormalized row col sign n U v z 0 0)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I (PairIndex I))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      ∃ (nz : ∀ t, NeZero (seq t ^ (2*r₀))) (hq₀ : ∀ t, aux t ∣ seq t ^ (2*r₀))
      (hd₀ : ∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ (2*r₀)),
      ∀ᶠ t in atTop, (seq t = sampledIndex (F t) (P t) (aux t) ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p (2*r₀)
          (stageSize d (level b d t) (j t)) (aux t) ∧
        seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p (2*r₀) (stageSize d (level b d t) (j t)) (aux t)) ∧
    ∀ [inst : NeZero (seq t ^ (2*r₀))] [facts : ∀ l : ↥(P t), Fact l.val.Prime],
    ∀ {d₀ d₁ : ℕ} {L : Type} [Field L] [NumberField L]
      (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d₁ ≃ SingleCol I (PairIndex I))
      (exc : Finset (Multiplicative (Fin d₁ → ZMod (seq t ^ (2*r₀))))),
      exc.card * ⌊smoothR (seq t)⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d₁ → ZMod (seq t ^ (2*r₀)))) →
      paidDownstreamAt (F:=L) (k:=2*r₀) (m:=seq t) ix single exc row col U hU
        (aux t) (P t) (hq₀ t) (hd₀ t) (singlePullForms28 (2*r₀) (F t)) e := by
  intro d h e F P
  obtain ⟨seq,aux,sc,nz,hq,hd,ev⟩ := singlePaidMasked30 r₀ hr row col sign n U v z hU hb (j:=j) stop p hp
  refine ⟨seq,aux,sc,nz,hq,hd,ev.mono ?_⟩
  intro t ht
  refine ⟨ht.1,?_⟩
  intro inst facts d₀ d₁ L fld nf ix single exc count
  unfold paidDownstreamAt
  exact (singlePaidFixed31 (F:=L) (k:=2*r₀) (m:=seq t) ix single exc count)
    row col U hU (aux t) (P t) (hq t) (hd t) (singlePullForms28 (2*r₀) (F t)) e (@ht.2 inst facts)

#print axioms paidDownstream
end Q484.CompareFull.Split
