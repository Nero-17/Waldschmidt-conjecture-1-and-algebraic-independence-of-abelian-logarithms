import Q484.ChartPhysical.Canonical
import Q484.ChartPhysical.Interpolation
import Q484.ChartPhysical.SignedSample
import Q484.ChartPhysical.SignedHeight
import Q484.NodeVary.JetPairing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartPhysical
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false
open Q484.General Q484.Criterion Q484.Tensor Q484.ReceivingFull
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false

/-- Localization is uniform over signed polynomial boxes. The restriction
of a complex embedding of the division field is not fixed here. -/
def EverySample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (k : ℕ) (seq : ℕ → ℕ) : Prop :=
    ∀ emb : K →+* ℂ, letI := emb.toAlgebra
    ∀ (ex : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
      complexExponential E ex → Function.Surjective ex →
    ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
      {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx),
      f ⁻¹ᵁ U K i ≠ ⊥ → (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U →
      (∀ z : Fin n → ℂ, ex (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ (a₀ d : ℕ) (B : ℝ), 0 ≤ B →
      ∃ e₁ e₂ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
        SignedGrid ex e t C (seq j) (aux j) k α d₀ k a₀ d B e₁ e₂ b T ∧
        ∀ z : Fin n → ℤ, 
          let y := fun i => (z i : ℂ)
          let M := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          M.submatrix (sampleIndex n) (sampleIndex n) =
            (periodDiagonal (2 * Real.pi * Complex.I)
              ((2 * (Real.pi : ℂ) * Complex.I) • LinearMap.toMatrix' (e.trans t).symm.toLinearMap) *
              jetMatrix y).transpose

theorem everySample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (h : PaperScale m aux)
    (hp : 2 ≤ k) (ha : 0 < α) : EverySample (n := n) E C aux α d₀ k m := by
  intro emb
  letI := emb.toAlgebra
  intro ex hex hs e t Idx _ f i hi hC ker a₀ d B hB
  obtain ⟨e₁,e₂,he,run⟩ := signedGrid hex hs e t f i hi C hC h hp ha.le d₀ k a₀ d ker hB
  refine ⟨e₁,e₂,he,?_⟩
  filter_upwards [run] with b hb
  intro T hT
  filter_upwards [hb T hT] with j hj
  refine ⟨hj,?_⟩
  intro z y M
  rw [← jetOrbit]
  ext i j
  exact signedSample_entry e t y i j

def Estimates {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (m₀ height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ)
    {I K : Type} [Fintype I] [Field K] [NumberField K] [Algebra F K] {r m : ℕ} [NeZero (m₀^k)]
    (label : (Fin n → ZMod (m₀^k)) →+ fieldRows Ext.total K)
    (Q : fieldRows Ext.total K)
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (idx : Fin r ≃ Fin k × Fin ⌈Q484.Scales.X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈Q484.Scales.X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈Q484.Scales.X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (im : F) (τ₀ : K →ₐ[F] ℂ) (ζ : K)
    (χ₀ : Multiplicative (FullGrid (Fin n) (m₀^k)) → Multiplicative (FullGrid (Fin n) (m₀^k)) →* Kˣ) : Prop :=
    let t := baseCoordinates ℂ params good
    let τ := τ₀.toRingHom
    let β := Fin ⌈Q484.Scales.X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(cutoff/8)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let X := Subtype P₀ × ((RetainedBox F₁ m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let Λ := Ξ × (Fin k × β)
    let Y := JetIndex d J × FullGrid (Fin n) N
    let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J
    let h₀ := flattenShift n
    let deg := ((n+1)*(D₀+d'+2)+2)*(cutoff+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cutoff/2 + 1
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
      (Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) * Real.exp ((m₀:ℝ)*R) + 2))
    let letters := BoundedAlphabet (I × (Fin k × β)) k m₀
    ∃ (raw : Λ → Matrix Y Y K) (poly : letters → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
        (bits : letters → ℕ),
    (∀ u, raw (trueIndex u) = shiftedJet (jetIndices d J) idx₀ 1
      (letterCoeff (poly u) ∘ letterCoordinates C Q label (h₀.symm (.inl ())) (shiftBlock h₀) Δ)) ∧
    (∀ u, (poly u).totalDegree ≤ deg) ∧
    jointEnvelope (K := K) (fun z => ∃ u j, (poly u).coeff j = z) Hq ∧
    (∀ (σ : K →+* ℂ) u j, ‖σ ((poly u).coeff j)‖ ≤ Real.exp Hq) ∧
    (∀ u, bits u ≤ bitsMax) ∧
    (∀ u j, ∃ b c : ℤ, (2:K)^(bits u) * (poly u).coeff j =
      (b:K) + (c:K) * algebraMap F K im) ∧
    ∃ w : ↥(allSelections (Fin k) (β × Fin d)) → P₂ ⊕ (Fin k → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n)))) c j) ∧
    let A := letterBlocks (G := G) P₀ F₁ m₀ L J
      (fun l : Ξ => l.2) towerSign raw w (fun _ : Fin k × β => χ₀) ζ q
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ U₀ : Matrix (JetIndex d J × FullGrid (Fin n) N) (JetIndex d J × FullGrid (Fin n) N) K,
    let corr := globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (G := G) (RetainedBox F₁ m₀ L) (fun _ : Fin k × β => U₀))
    ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × FullGrid (Fin n) N) * (2*(cc:ℝ)) ∧
      letterRates p place ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
        (fun i : Option (Ξ × (Fin k × β)) => Option.elim i 1 raw * U₀) ∧
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      letterRates p place budget (fun i => A i * corr) ∧
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) ∧
    let s₁ := ⌈R^31⌉₊^2
    ∀ {Cp : Type}
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra F Cp]
    [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[F] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap K (receiveField K p place w) a‖)
    {ep : (Fin n → Cp) → Ext.ambientPoints Cp}
    (ctrl : jetControl Ext params good ep C radius rad)
    (log : Ext.points →+ (Fin n → Cp)) (hlog : Ext.normalizedLog p params log) (point : Ext.points)
    (bShift : ↥(primesOverFinset place (𝓞 K)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 K)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (hmarked : ∀ w x, receivingPoints Ext (σ w) (gridBlock Q label x none) =
      receivingPoints Ext (σ w) (gridBlock 0 label (discShear (bShift w) x) none) +
        ep (((x.1.val : Cp)/N) • log point))
    (add : ∀ a b : Fin n → Cp, ‖a‖ ≤ rad → ‖b‖ ≤ rad → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : Cp, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hv : ‖log point‖ < rad/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock 0 label y j)))
    (hrad : 0 < radius)
    (rx : ∀ w x, accept w (discShear (bShift w) x) → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock Q label x j)))
    {e₂ Cinc : ℕ}
    (sel : gridSelection (E := Ext) C Q label place p g s₁ c e₂ height Cinc H₀ G₁)
    (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (hfield : (Module.finrank ℚ K:ℝ)+Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁)
    (W : Fin d → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hw : jointEnvelope (K := K) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hwA : ∀ (ψ : K →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label ((flattenShift n).symm (.inl ())) (shiftBlock (flattenShift n)) Δ x j)
    (Hpoint : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := K)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (q₁ : ℕ)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces K place).card + Fintype.card (InfinitePlace K)) *
      Fintype.card (FullGrid (Fin n) N)) * s₁.choose c) < q₁^c)
    (ha₁ : ∀ w x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (fw : fullBallApproximation K)
    (hnq : ⌊R^31⌋₊ ≤ q₁) (hP : Hpoint ≤ R^(65:ℝ)) (hprime : ¬p ∣ N),
    let prec := precision α m₀ aux
    let cut := discCutoff bitsMax deg J radius rad (2*prec)
    JetDiscBounds p place σ C Δ h₀ label (log point) bShift m₀ J poly cut ⌊R^31⌋₊ c (2*cc)
      budget prec (prec*R^expo) (prec*R^d₀) raw U₀

/-- The same family supplies both estimates before choosing a node box.
The analytic conclusion at complex embeddings applies uniformly to every
polynomial of the displayed mass and degree. -/
def JetInterpolation (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    ∃ D₁ : Matrix (Fin l) (Fin l) ℂ, D₁ * shiftBasisMatrix h period t mark = 1 ∧
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75 ≤ d₀ ∧ 1 ≤ Q₀ ∧
    EverySample (n := n) E C aux α d₀ k m ∧
    let a := d₀+2+(62*(g+1)+4)
    let expo := 3*(((g:ℝ)+5)*65)+1
    ∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    let s := ((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1
    ∀ C₀ : ℝ, s+20 ≤ C₀ → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ k
    let P := precision α (m j) (aux j)
    let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
    let side := ⌊(m j:ℝ)*(aux j:ℝ)^(2*α)*R^C₀⌋₊
    let β := Fin ⌈Q484.Scales.X (m j)^3⌉₊
    0 < N ∧ ∀ [NeZero N] [Nonempty β],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      let ψ := fun σ => (conjugateEmbedding K (D j) Ω σ).toRingHom
      ∃ ζ : D j, IsPrimitiveRoot ζ N ∧ τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
      let G := Multiplicative (FullGrid (Fin n) N)
      ∃ χ₀ : G → G →* (D j)ˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin l → ℤ) (y : G),
      τ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : D j) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) ∧
      ∀ {I : Type} [Fintype I] {r m₁ : ℕ} (idx : Fin r ≃ Fin k × β × Fin l)
        (coord : Fin m₁ ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)) (Fin k → β)) × (Fin k → Letter (Fin n)))
        (active : I → Fin m₁) (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), 0 < m₁ →
        Estimates (k := k) C params good period mark Δ p place d₀ g cc (aux j) (m j)
          height c b₁ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d w₀ Q₀ (label j) (Q j)
          (fun _ => D₁) idx coord active S im (conjugateEmbedding K (D j) Ω 1) ζ χ₀

theorem jetInterpolation [IsAlgClosed Ω] (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (hα : 0 < α)
    (roots : ∀ᶠ j in atTop, ∀ z : Ω, z ^ (m j ^ k) = 1 → z ∈ D j)
    (hexp : complexExponential E exp) (him : im^2 = -1)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (hr : 0 < rad) (hr1 : rad ≤ 1)
    (wit : registerWitnessBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period exp mark aux α) :
    JetInterpolation (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period mark aux α Δ height c b₁ e₁ B H₀ G₁ radius rad Hw := by
  obtain ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ :=
    canonicalRows E C im p place R₀ params good period exp mark aux α hscale hk hα roots wit
  unfold JetInterpolation
  intro t g l h
  refine ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,everySample E C aux α d₀ hscale hk hα,?_⟩
  intro a expo
  have hrange := interpolation C params good period mark hexp Δ hΔ p place d₀ g cc hscale hk
    height c b₁ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d w₀ Q₀ hα le_rfl hr hr1 hd hQ₀ le_rfl
  filter_upwards [run] with b hb
  intro T hT s C₀ hC₀
  filter_upwards [hb T hT C₀ hC₀,hrange] with j rows stage
  intro R N β
  let P := precision α (m j) (aux j)
  let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
  let side := ⌊(m j:ℝ)*(aux j:ℝ)^(2*α)*R^C₀⌋₊
  obtain ⟨hn,rows⟩ := rows
  refine ⟨hn,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := rows
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ
  let ψ := fun σ => (conjugateEmbedding K (D j) Ω σ).toRingHom
  refine ⟨ζ,hζ,hτ,?_⟩
  intro G
  obtain ⟨χ₀,hχ,hmul,hpair⟩ := Q484.NodeVary.jetPairing n τ ζ hζ.pow_eq_one hτ
  refine ⟨χ₀,hχ,hmul,hpair,?_⟩
  intro I inst r m₁ idx coord active S hm₁
  obtain ⟨raw,_,hpoly,hcor⟩ := letters idx coord active S hm₁
  exact stage (label j) hinj ho (Q j) hfix (fun _ => D₁) idx coord active S
    (conjugateEmbedding K (D j) Ω 1) ζ side P Wmax ψ im him ⟨raw,hpoly,hcor⟩ χ₀ hpair

#print axioms jetInterpolation
end Q484.ChartPhysical
