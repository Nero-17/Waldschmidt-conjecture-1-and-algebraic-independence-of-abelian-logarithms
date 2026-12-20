import Q484.SignedFull.SinglePullForms28
import Q484.SignedFull.SingleSamplingLower26
import Q484.SignedFull.SinglePaidFourModel25
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F : Type} [Field F]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)




open Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singlePaidPullSampling28 [NumberField F] {Vars : Type} [Nonempty β]
    {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {τ : F →+* ℂ}
    {χ : G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F)) (y : Vars → F)
    (row col : (PairIndex I) → I) (z : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    (ω : ℂ) (coeff : (Fin k → Col I (PairIndex I)) → ℂ)
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    {c s₀ deleted : ℕ} (hR : 0 < smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix A₀ A₀ F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card A₀)
    (mask : R₀ → BoundedFrequency d m → Finset A₀)
    (hbad : ∀ r u, (mask r u).card ≤ deleted)
    (lift : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hl : ∀ r u, ((lift r u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card A₀:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hk : 0 < k)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (e n₀ : ℂ) (v₀ : I → ℂ × ℂ) (z₀ : PairIndex I → ℂ)
    (H₀ : ℕ → ℤ) (ε : ℕ → ℝ) (j l : ℕ)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] (hD : D ≤ ∏ l ∈ pool, l)
    (prime q : ℕ) :
    let w₁ := markNormalized row col e n₀ A v₀ z₀ 0 0
    let x := selectTensor ℂ k (pureCoordinates k w₁)
    let forms := singlePullForms28 k (stageForms (symmetryForms (Col I (PairIndex I)) k)
      (pureCoordinates k w₁) H₀ ε j)
    let scalar := fun _ : Fin k => (Sum.inl () : SingleCol I (PairIndex I))
    m = sampledIndex forms pool q →
    ConditionedAt scalar x forms pool prime k l q →
    ∀ (hq : q ∣ m^k) (hdiv : ∀ p : ↥pool, p.val ∣ m^k)
      (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin k → SingleCol I (PairIndex I)) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := (samplingSubgroup scalar pool hq hdiv B).map
        (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) single) (m^k)).toAddMonoidHom
      ∀ (U : Submodule ℚ ((Fin k → Fin d) → ℚ)),
      Module.finrank ℚ U < Module.finrank ℚ (equationSpace ℚ forms) →
      ∀ {b : ℝ}, U ≠ ⊥ → ∀ {height : ℕ}, (2:ℝ)^height ≤ b →
    (∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ))) →
    (Metric.infDist (WithLp.toLp 2 ((ω^k) • (fun u : Fin k → Fin d =>
      tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) coeff (selectCol ∘ single ∘ u))))
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    Function.Injective χ → S.index = m ∧
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm G := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    let new := fun r u => eraseRows (mask r u) (waveShear perm (op r u)) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift r u).map MvPolynomial.C
    ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
      Four (relabelGroup g₀ S) (D:ℝ) b m direction ∧
      LocalizedLetters D E target power (K+1) Cside C S g₀ direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ a).map (MvPolynomial.eval y))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro w₁ x forms scalar hm sample hq hdiv B hcB S U hu b hne height hb basis hclose hχ
  have hind : S.index = m := by
    refine (AddSubgroup.index_map_equiv _ (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) single) (m^k))).trans ?_
    obtain ⟨_,_,hsamp⟩ := sample.2.2.2.2.2.2
    clear S
    revert hq hdiv
    rw [hm]
    intro _ _
    exact (hsamp B hcB).1
  have lower := orbitSmallerIndex (w:=Module.finrank ℚ (equationSpace ℚ forms)) (D:=D)
    (Equiv.arrowCongr (Equiv.refl (Fin k)) single) (samplingSubgroup scalar pool hq hdiv B)
    (fun γ V hV => sampling_smaller_index scalar pool hq hdiv forms B hcB γ V hV D hD)
  have result := singlePaidFourModel25 (k:=k) (d:=d) (m:=m) (F:=F) (Vars:=Vars) (D:=D) (w₀:=Module.finrank ℚ (equationSpace ℚ forms)) (I:=I) (g:=g) (χ:=χ) (τ:=τ) (h₀:=h₀) (ζ:=ζ) ix single rr cc ff hf sh hs hv op y row col z n hn Ω A hA ω coeff model w hw hR hc T ht hd mask hbad lift hl hk S hind idx lower U hu hne hb basis hclose hχ
  exact And.intro hind result

#print axioms singlePaidPullSampling28
end Q484.CompareFull.Split

