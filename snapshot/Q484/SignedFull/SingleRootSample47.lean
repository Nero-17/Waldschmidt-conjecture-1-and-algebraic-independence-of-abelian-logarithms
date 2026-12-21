import Q484.SignedFull.SingleRootAll46
import Q484.SignedFull.SinglePaidSample45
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
def singleRootSampleOutput47 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (k m q : ℕ) [inst : NeZero (m^k)] [Nonempty (Fin ⌈(X m)^3⌉₊)] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (forms : Set ((Fin k → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin k → SingleCol I (PairIndex I))
    (d : ℕ) (F : Type) [Field F] [NumberField F]
    (β : F →ₐ[ℚ] ℂ)
    (ζ : F) (χ : Multiplicative (Fin d → ZMod (m^k)) →
      Multiplicative (Fin d → ZMod (m^k)) →* Fˣ) : Prop :=
    ∀ (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin k → SingleCol I (PairIndex I)) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
    ∀ {Vars : Type} [Nonempty (Fin ⌈(X m)^3⌉₊)],
    ∀ {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    (σ : F →ₐ[ℚ] ℂ)
    , let τ := σ.toRingHom


    ∀
    {h₀ : (Fin k → Fin d) → F}
 {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))

    (op : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (MvPolynomial Vars F)) (y : Vars → F)
    (param : MarkParam I (PairIndex I) → ℂ) (n₁ : ℂ) (hn : n₁ ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) 
    (ω : ℂ) (coeff : (Fin k → Col I (PairIndex I)) → ℂ)
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col param n₁ hn Ω U hU)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    {c s₀ deleted : ℕ} (hR : 0 < smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))))
    (mask : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))))
    (hbad : ∀ r u, (mask r u).card ≤ deleted)
    (lift : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (hl : ∀ r u, ((lift r u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d) (hD : D ≤ ∏ l ∈ pool, l),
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
    S.index = m ∧
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm (Multiplicative (Fin d → ZMod (m^k))) := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    let P₁ := ↥((fullSelectionIndices (Fin k) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → (Fin ⌈(X m)^3⌉₊))
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      ((Fin k × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let I := Subtype P × ((RetainedBox full m J × ((Fin k × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^k))))) × ((Fin k × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    let new := fun r u => eraseRows (mask r u) (waveShear perm (op r u)) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift r u).map MvPolynomial.C
    ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
      Four (relabelGroup g₀ S) (D:ℝ) b m direction ∧
      LocalizedLetters D E target power (K+1) Cside C S g₀ direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ a).map (MvPolynomial.eval y))
      H (d^k*full.card) (m^k) (gridS k m)

theorem singleRootSample47 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (k m q : ℕ) [inst : NeZero (m^k)] [Nonempty (Fin ⌈(X m)^3⌉₊)] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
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
    ∀ (β : F →ₐ[ℚ] ℂ)
      (ζ : F) (χ : Y → Y →* Fˣ),
      β ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
      (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      singleRootSampleOutput47 row col U hU k m q pool hq hdiv forms scalar d F β ζ χ := by
  intro w₁ forms scalar hm sample d F fld num root Y β ζ χ hζ hv
  have paid : singleRootAllOutput46 row col U hU k m q pool hq hdiv forms scalar d F β ζ χ := by
    exact singleRootAll46 row col U hU k m q pool hq hdiv hk sign n v z H ε j l p
      hm sample d F root β ζ χ hζ hv
  unfold singleRootAllOutput46 at paid
  unfold singleRootSampleOutput47
  intro B hB Vars ne E D target power K Cside C g σ τ
  intro h₀ d₀ ix single rr cc ff hf sh hs op y param n₁ hn Ω ω coeff model w hw
  intro c s₀ deleted hR hc T ht hd mask hbad lift hl idx hD
  exact @paid Vars ne E D target power K Cside C g σ h₀ d₀ ix single rr cc ff hf sh hs
    op y param n₁ hn Ω ω coeff model w hw c s₀ deleted hR hc T ht hd mask hbad lift hl idx hD B hB

#print axioms singleRootSample47
end Q484.CompareFull.Split
