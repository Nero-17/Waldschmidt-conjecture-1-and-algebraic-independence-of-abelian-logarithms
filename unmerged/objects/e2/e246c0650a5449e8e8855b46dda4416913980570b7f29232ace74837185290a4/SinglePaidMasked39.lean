import Q484.SignedFull.SinglePaidMultipleAt32
import Q484.SignedFull.SingleOrbitCoefficients35
import Q484.SignedFull.SingleMaskedDelete26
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
def singlePaidMaskedTarget39 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (r₀ m q : ℕ) [NeZero (m^(2*r₀))] (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^(2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ m^(2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    : Prop :=
    let k := 2*r₀
    let Vars := MarkParam I (PairIndex I)
    ∀ {d : ℕ} {F : Type} [Field F] [NumberField F] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {L₀ L : Type} [Field L₀] [Field L] [NumberField L₀] [NumberField L]
    [Algebra L₀ L] [Algebra L F] [Algebra L₀ F] [IsScalarTower L₀ L F] [IsScalarTower ℚ L F]
    (τ₀ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F)
    {χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ}
    {ζ : F}
 {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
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
    (grid : ℕ) (x : Vars → Fin grid) (mult : ℕ) (hmult : 0 < mult)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
    let n₁ := (mult : ℂ)
    let hn : (mult : ℂ) ≠ 0 := by exact_mod_cast hmult.ne'
    let τ := (orbitEmbedding τ₀ γ).toRingHom
    let y := fun i => gridNode F (x i)
    let param := fullPoint a (some x)
    let ω := (2 * Real.pi * Complex.I : ℂ)
    let coeff := fun j => τ₀ (MvPolynomial.eval y (coefficients row col r₀ f a F j))
    let w := fun i : Fin k → Fin d => coefficients row col r₀ f a F (selectCol ∘ single ∘ i)
    let h₀ := fun i => MvPolynomial.eval y (w i)
    ∀
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col param n₁ hn Ω U hU)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))

    {c s₀ : ℕ} (hR : 8 ≤ smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(s₀:ℝ)))
    {Places : Type} (except : Places → Finset (Multiplicative (Fin d → ZMod (m^k))))
    (count : ∀ v, (except v).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))))
    (v : Places),
    let deleted := Fintype.card (JetIndex d (jetOrder m)) *
      (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
    let mask := fun (_ : Fin k × Fin ⌈(X m)^3⌉₊) (_ : BoundedFrequency d m) =>
      Finset.univ (α := JetIndex d (jetOrder m)) ×ˢ except v
    ∀
    (lift : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F)
    (hl : ∀ r u, ((lift r u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d) (hD : D ≤ ∏ l ∈ pool, l),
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

theorem singlePaidMasked39 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (r₀ m q : ℕ) [NeZero (m^(2*r₀))] (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^(2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ m^(2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    (paid : singlePaidMultipleAt32 row col U hU r₀ m q pool hq hdiv forms scalar) :
    singlePaidMaskedTarget39 row col U hU r₀ m q pool hq hdiv forms scalar := by
  unfold singlePaidMaskedTarget39
  intro k Vars d F fld num ne E D target power K Cside C g L₀ L fld₀ fldL num₀ numL al₀ al alF tower towerQ
  intro τ₀ γ χ ζ d₀ ix single rr cc ff hf sh hs hv op f a grid x mult hmult Ω
  intro n₁ hn τ y param ω coeff w h₀ model c s₀ hR hc T ht Places except count v deleted mask lift hl idx hD
  obtain ⟨hd,hbad⟩ := singleMaskedDelete26 (JetIndex d (jetOrder m)) hR except count
  have heq : (fun j => τ (MvPolynomial.eval y (coefficients row col r₀ f a F j))) = coeff :=
    (singleOrbitCoefficients35 (L₀:=L₀) τ₀ row col r₀ f a x (fun _ => U) (fun _ => Ω) γ).2.2
  rw [← heq] at model ⊢
  unfold singlePaidMultipleAt32 at paid
  refine paid (E:=E) (target:=target) (power:=power) (K:=K) (Cside:=Cside) (C:=C)
    (d₀:=d₀) (d:=d) (F:=F) (D:=D) (g:=g) (χ:=χ) (σ:=orbitEmbedding τ₀ γ)
    (ζ:=ζ) (c:=c) (s₀:=s₀) (deleted:=deleted) ix single rr cc ff hf sh hs hv op f a grid x mult hmult Ω
    ?_ (lt_of_lt_of_le (by norm_num) hR) hc T ht hd mask (fun _ _ => hbad v) lift hl idx hD
  exact model

#print axioms singlePaidMasked39
end Q484.CompareFull.Split