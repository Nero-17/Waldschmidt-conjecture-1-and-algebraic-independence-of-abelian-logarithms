import Q484.Main.ThreeFourN7
import Q484.ChartPhysical.FullCube
open Q484.General
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.ReceivingFull
open Q484.Tensor Finset
open scoped Fin.CommRing
set_option maxRecDepth 4096
set_option pp.maxSteps 100
set_option Elab.async false
set_option synthInstance.maxHeartbeats 15000
open Q484.Criterion
open Q484.Local Q484.Smooth
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Scales Q484.FourierCut
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000

open Q484.ChartPhysical
open Q484.Unnumbered20
def threeFourN7Result {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NormedField Cp] [CharZero Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    {V : AbelianVariety K} {E : VectorExtension V}
    {J : Type} [Fintype J] {n : ℕ} (m D power : ℕ) (α : ℝ) (d₀ k₀ : ℕ) (paper : Bool) [NeZero (m^power)] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n → ZMod (m^power)) →+ fieldRows E.total F)
    (v : Fin n → Cp) (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod (m^power))
    {A B' : Type} {k : ℕ} (m₀ : ℕ) [DecidableEq (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀))]
    (q : BoundedAlphabet (A × B') k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (cut c c₀ : ℕ) (size prec S : ℝ)
    (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' →
      Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) F)
    (U₀ : Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) F) : Prop :=
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let N := m^power
    let order := sectionOrder paper m k₀
    let n₀ := ⌊(smoothR m)^31⌋₊
    let budget := precision α m D * (smoothR m)^d₀
    let h := flattenShift n
    (cut:ℝ) ≤ budget ∧
    (∀ u, ((q u).totalDegree:ℝ) ≤ budget) ∧
    (∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^budget) ∧
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let i := h.symm (.inl ())
    let e := shiftBlock h
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
    let places := primesOverFinset place (𝓞 F)
    let Ξ := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B'
    letI : DecidableEq (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) := fun a b => instDecidableEqProd a b
    let U₁ : Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N))
      (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F := U₀
    let Z₁ : Ξ → Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N))
      (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F := Z
    let perm := discJetPerm b l order
    let raw := boundedExtension m₀ (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l order) idx 1 (jet u)) ()
    ∃ x : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* Cp, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ x w = v) ∧
    ∃ corr : Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F,
    ∃ lift : Ideal (𝓞 F) → Ξ → Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F, ∃ bad : ℕ,
    let shift := fun v r => waveShear (perm v) (raw r) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      (lift v r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (∀ v ∈ places, ∀ j (g : Multiplicative (FullGrid (Fin n) N)), perm v (j,g) = (j,discAutomorphism b v g)) ∧
    (∀ v ∈ places, ∀ r, (lift v r).rank ≤ bad + (1-corr).rank) ∧
    (1-corr).rank * n₀ ≤ 2*c*Fintype.card (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) ∧
    bad * n₀ ≤ Fintype.card (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) * (1+c₀) ∧
    (∀ v ∈ places, ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ S) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ places, ∀ r i j a,
      ‖τ.embedding ((shift v r i j).coeff a)‖ ≤ Real.exp S) ∧
    jointEnvelope (fun z => ∃ v : ↥places, ∃ r i j a, (shift v.val r i j).coeff a = z) S ∧
    (∀ M : ℝ, 1 ≤ M →
    let d := ⌈S⌉₊
    let family := fun y : F => ∃ (z : Fin n → ℤ), (∀ i, |(z i : ℝ)| ≤ M) ∧
      ∃ v : ↥places, ∃ r i j, eval (fun i => (z i : F)) (shift v.val r i j) = y
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ (v : FinitePlace F) y, family y → v y ≤ Real.exp (f v)) ∧
      (∀ (w : InfinitePlace F) y, family y →
        ‖w.embedding y‖ ≤ Real.exp (S + d * Real.log M + n * Real.log ((d : ℝ) + 1))) ∧
      (∀ q, coefficientCost q f (fun _ => 0) +
        (S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) ≤
        2*S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) ∧
      jointEnvelope family (S + d * Real.log M + n * Real.log ((d : ℝ) + 1))
    ) ∧
    (∀ w : ↥places, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z₁ ((t,a),r) * U₁) i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j)))) ∧
    ∀ emb : K →+* ℂ, letI := emb.toAlgebra
    DiscBoxes C m D power α d₀ k₀ paper label Δ c c₀ S
      (fun w : ↥places => perm w.val) (fun w (u : BoundedAlphabet (A × B') k m₀) => shift w.val (trueIndex u))
end Q484.Main
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.ChartPhysical
open Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.Local Q484.Division Q484.Geometry Q484.TangentBase Q484.Spread Q484.ReceivingFull
set_option linter.unusedVariables false

open Q484.General NumberField IsDedekindDomain Filter MvPolynomial

def ThreeFourStageN7 {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (m₀ height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (paper : Bool := false) : Prop :=
    ∀ {I K : Type} [Fintype I] [Field K] [NumberField K] [Algebra F K] [NeZero (m₀^k)]
    (label : (Fin n → ZMod (m₀^k)) →+ fieldRows Ext.total K)
    (Q : fieldRows Ext.total K)
    (τ₀ : K →ₐ[F] ℂ) (im : F) (him : im^2 = -1)
    (r : I → Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ)
    (hr : ∀ w i, ‖(r w i : ℂ)‖ ≤ (m₀:ℝ)),
    let t := baseCoordinates ℂ params good
    let β := Unit
    let R := smoothR m₀
    let J := sectionOrder paper m₀ k
    let N := m₀^k
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let Λ := Ξ × (Fin k × β)
    let Y := JetIndex d J × FullGrid (Fin n) N
    let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J
    let h₀ := flattenShift n
    let freq := fun (w : Λ) => r w.1.1
    let deg := ((n+1)*(D₀+d'+2)+2)*(cutoff+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cutoff/2 + 1
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
      (Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) * Real.exp ((m₀:ℝ)*R) + 2))
    let letters := BoundedAlphabet (I × (Fin k × β)) k m₀
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∀ (family : I → Matrix Y Y K) (U₀ : Matrix Y Y K),
      (∀ w, polynomialRowBits C params good Q label (h₀.symm (.inl ())) (shiftBlock h₀)
        idx₀ cutoff bitsMax D₀ d' Q₀ im ‖shiftDelta (shiftBasisDelta h₀ period t mark) (r w)‖ (family w)) →
    ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × FullGrid (Fin n) N) * (2*(cc:ℝ)) →
      letterRates p place ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
        (fun i : Option I => Option.elim i 1 family * U₀) →
    let raw := fun w : Λ => family w.1.1
    ∃ (poly : letters → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
        (bits : letters → ℕ),
    (∀ u, raw (trueIndex u) = shiftedJet (jetIndices d J) idx₀ 1
      (letterCoeff (poly u) ∘ letterCoordinates C Q label (h₀.symm (.inl ())) (shiftBlock h₀) Δ)) ∧
    (∀ u, (poly u).totalDegree ≤ deg) ∧
    jointEnvelope (K := K) (fun z => ∃ u j, (poly u).coeff j = z) Hq ∧
    (∀ (σ : K →+* ℂ) u j, ‖σ ((poly u).coeff j)‖ ≤ Real.exp Hq) ∧
    (∀ u, bits u ≤ bitsMax) ∧
    (∀ u j, ∃ b c : ℤ, (2:K)^(bits u) * (poly u).coeff j =
      (b:K) + (c:K) * algebraMap F K im) ∧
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
    threeFourN7Result p place σ m₀ aux k α d₀ k paper C Δ label (log point) bShift m₀ poly cut c (2*cc)
      budget prec (prec*R^expo) raw U₀

theorem threeFourStageN7 {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp)
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (hΔ : SectionDirectionsL (E := Ext) C params good Δ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc : ℕ)
    {seq degs : ℕ → ℕ} (scale : PaperScale seq degs) (hk : 2 ≤ k)
    (height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (hα : 0 < α)
    (hb : 3*(((g:ℝ)+5)*65)+1 ≤ expo) (hr : 0 < rad) (hr1 : rad ≤ 1)
    (hd : k+75 ≤ d₀) (hQ₀ : 1 ≤ Q₀) (ha : d₀+2+(62*(g+1)+4) ≤ a) (paper : Bool := false) :
    ∀ᶠ j in atTop, ThreeFourStageN7 (k := k) C params good period mark Δ p place d₀ g cc (degs j)
      (seq j) height c b₀ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d' w₀ Q₀ paper := by
  have hA : 0 ≤ ((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2) := by
    have := Real.log_nonneg hQ₀
    positivity
  filter_upwards [cubeStage C params good period mark hexp Δ hΔ p place d₀ g cc scale hk
    height c b₀ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d' w₀ Q₀ hα hb hr hr1 hd hQ₀ ha paper,
    tower_candidate (V := Unit ⊕ (Option (Fin n) × ρ)) scale hα k d₀
      ((n+1)*(D₀+d'+2)+2) w₀ 1 hd _ radius rad hA hr hr1] with j stage masses
  unfold ThreeFourStageN7
  intro I K _ _ _ _ nz label Q τ₀ im him r hr₀ t β R J N cutoff d Ξ Λ Y idx₀ h₀ freq deg bitsMax Hq letters budget
  intro family U₀ hfamily hU hrates Z
  obtain ⟨poly,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,run⟩ := stage label Q τ₀ im him r hr₀ family U₀ hfamily hU hrates
  refine ⟨poly,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,?_⟩
  intro s₁ Cp _ _ _ _ _ _ σ hσ ep ctrl log hlog point bShift accept zero hmarked add ultra hv
  intro ry hrad rx e₂ Cinc selection hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint
  intro q₁ hq₁ ht₁ ha₁ fw hnq hpointSize hprime
  intro prec cut
  have bounds := run σ hσ ctrl log hlog point bShift accept zero hmarked add ultra hv
    ry hrad rx selection hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint
    q₁ hq₁ ht₁ ha₁ fw hnq hpointSize hprime
  refine threeFourN7 p place σ (seq j) (degs j) k α d₀ k paper C Δ label (log point) bShift
    (seq j) poly cut c (2*cc) budget prec (prec*R^expo) Z U₀ bounds deg Hq hdeg hAq ?_
  intro hdg hcfs ψ u
  obtain ⟨_,_,_,_,mass⟩ := masses ((seq j:ℝ)*R) (by rw [pow_one])
  exact (mass (K := ℚ) poly hdg hcfs).2.2 ψ.toRatAlgHom u

#print axioms threeFourStageN7
end
end Q484.ChartPhysical
