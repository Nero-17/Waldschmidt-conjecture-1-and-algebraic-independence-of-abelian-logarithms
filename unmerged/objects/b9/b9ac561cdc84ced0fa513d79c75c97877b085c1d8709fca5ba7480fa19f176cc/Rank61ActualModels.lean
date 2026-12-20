import Q484.HeightFull.Rank61AllCModel
import Q484.HeightFull.ChosenJointOrbit
import Q484.HeightFull.ChosenStageJoint
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection
theorem rank61ActualModels (γ : ℝ) [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁)
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) 
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (hv : 154 ≤ v₀) (s₀ : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)]
    [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)]
    (ii : L) (hii : algebraMap L ℂ ii = Complex.I)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (τ : F →ₐ[ℚ] ℂ) 
    (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a),
    let k := 2*r
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ)*smoothR m^20⌉₊
    let G := Multiplicative (Fin d → ZMod N)
    ∀ (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    S.index = m → (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) →
    chosenStageModelData ix row col r f a 5 Ω U hΩ hU power m S (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let phase := (divisionQ : Fin k × β → G → Fin d → ZMod N)
    let hq : ∀ a, Function.Bijective (phase a) := divisionQ_bijective
    ∀ (ζ : F) (χ₀ : G → G →* Fˣ)
    (hχ₀ : Function.Injective χ₀) (hval : ∀ x y, (χ₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ^N = 1)
    {B A₁ : Type} [AddCommGroup B] [AddCommGroup A₁]
      (basis : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r))) (coord : B → Fin 3 → F)
      (root : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
      (hn : n.Coprime (m^(2*r)))
    (expE : (ℂ × ℂ) →+ A₁)
    (conj : ∀ g : F ≃ₐ[L] F, let σ := orbitEmbedding τ g
      ∃ (basis' : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r)))
        (root' : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ)) (ι : B →+ A₁),
        σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^(2*r):ℕ):ℂ)) ∧
        (∀ v : ℤ × ℤ, ι (basis'.symm ((v.1 : ZMod (m^(2*r))),(v.2 : ZMod (m^(2*r))))).val =
      expE (Ω ((v.1:ℂ)/((m^(2*r):ℕ):ℂ),(v.2:ℂ)/((m^(2*r):ℕ):ℂ)))) ∧
        (∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      curve.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - curve.ζ z, curve.X z, curve.Y z] r))
    (L₀ : Type) [Field L₀] [IsAlgClosed L₀] [Algebra L₀ ℂ]
    (recvHeight : ℝ) [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : Q484.Local.complexBallApproximation F),
    let V := ↥(primesOverFinset place (𝓞 F))
    ∀ (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r))))) 
    (hshift : ∀ v, ∃ T₀ : CoordinateAut (Col I (PairIndex I)) (m^(2*r)), shift v = orbitGridPerm ix T₀)
    (hg : ∀ g : F ≃ₐ[L] F, orbitEmbedding τ g (algebraMap ℚ F (Wbase.c₄/12)) = curve.g₂)
    {L₁ : PsiAxis I → Type} (axis : Sigma L₁ ≃ J)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (small : I → F) (cut : ℕ)
    (except : V → BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hbad : ∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d),
    let g₂ := algebraMap ℚ F (Wbase.c₄/12)
    let series := fun u => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ Wbase.b₂))) axis (letter u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    let P := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    (m:ℝ) ≤ P → P*(smoothR m)^(u₀+v₀+v₀+50) ≤ (m:ℝ)^2 →
    ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
    max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) →
    (cut:ℝ) ≤ P*(smoothR m)^a₀ →
    (∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (small i)‖ ≤ (m:ℝ)^5) →
    (∀ (σ : F →ₐ[ℚ] ℂ) u, ((letter u).totalDegree:ℝ) ≤ P*(smoothR m)^a₀ ∧
       simplexMass (MvPolynomial.map σ.toRingHom (letter u)) ≤ Real.exp (P*(smoothR m)^a₀)) →
    let point := chosenGeneratorPoint ix basis coord (fun a => ((root a).val.toMul : F))
    let poly := fun u y k => jetCut ((chosenPsiSeries ix row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let R₀ := smoothR m
    ∀ (hr₀ : 2 ≤ R₀) (hc : (s₀:ℝ) ≤ R₀^64) (costU recv arch : ℝ)
    (values : (BoundedFrequency d m) → G → (Fin d → ℕ) → F)
    (data : jetRowCosts p place J₀ (fun u y k (_ : Unit) => values u y k) R₀ c costU recv arch)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts p place J₀ (fun u y k level => (poly u y k).coeff level) R₀ s₀ polyCost polyRecv polyArch)
    (hv₀ : 0 ≤ recvHeight)
    (M : ℝ) (hM : 0 ≤ M) (hrcv : recv ≤ M) (hbc : recvHeight + R₀^192 ≤ M),
    let raw := fun u => productJet J₀ (values u)
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let cap := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    costU ≤ cap*Real.log 2 → arch ≤ cap →
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (hf : aeval (projectMarks x) f = 0) (D₀ : ℕ)
    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)
    [DecidablePred (pairedProlongation (F := F) L)]
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))],
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let lim := P₀*rad^(A-1)
    let precision₀ := Q484.Scales.precision α₁ m Δ
    let Y₀ := JetIndex d J₀ × G
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    (m:ℝ)*rad^25 ≤ M → M ≤ lim → precision₀ ≤ lim → costU + 2*polyCost ≤ lim →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ₀ v (values u y j) - eval (incl v ∘ x)
        (MvPolynomial.map (σ₀ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*precision₀)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ₀ v (values u y j)‖ ≤ (2:ℝ)^recvHeight) →
    (∀ u y k, (∑ t, k t) ≤ J₀ → (poly u y k).totalDegree ≤ D₀) →
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let archLift := (Fintype.card Y₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^level / (p:ℝ)^ee)^2
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f a)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    (deg:ℝ) ≤ archM →
    Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) rightB) ≤ (2:ℝ)^archM →
    ∃ T : Matrix Y₀ Y₀ F, ((1-T).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(s₀:ℝ)) ∧
    ∃ corr : Matrix Y₀ Y₀ F, ∃ lift : ↥(primesOverFinset place (𝓞 F)) → BoundedFrequency d m → Matrix Y₀ Y₀ F,
    let repl := fun v u => eraseRows ((Finset.univ (α := JetIndex d J₀)) ×ˢ except v u)
      (waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))) *
      (waveShear (productPerm d J₀ (shift v)) T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) +
      (lift v u).map MvPolynomial.C
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun _ => repl w)
      (fun v => coefficients row col r f a F (ix ∘ v)) χ ζ phase
    let length := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
    ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(c:ℝ)) ∧ jointEnvelope (fun z => ∃ u i j, (raw u * corr) i j = z) costU ∧ Q484.Scales.precision (exponent d (2*r)) m Δ * smoothR m ^ γ < ((m^2+1 : ℕ):ℝ) ∧
    ∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      , ∀ node : MarkParam I J → Fin (m^2+1),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H length (m^(2*r)) (gridS (2*r) m) := by
  filter_upwards [rank61AllCModel (I:=I) («J»:=PairIndex I) (d:=d) r b j seq power budget C₁ E Cside γ scale,
    scale.m_top.eventually (chosenStageJoint ix row col r f a 5 Ω U hΩ hU hr p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow n hpos hdet periods ha₀ hb₀ curve simple zeros hd hp hv c s₀)] with i grid stage
  intro m Δ archM W₀ Base _ _ place _ _ _ L _ _ _ E₀ _ _ x F _ _ _ _ _ _ _ _ nz nb ii hii hfield τ hτ
  intro k N β J₀ J₁ G M₀ S h U₀ hs hsample model P₁ full phase hq ζ χ₀ hχ₀ hval hζ hroot
  intro B A₁ _ _ basis coord root hn expE conj L₀ _ _ _ recvHeight _ fw V shift hshift hg L₁ axis letter small cut except hbad idx
  intro g₂ series terms q P hP hsize hside hC hloss hcut hsmall hletters point poly R₀ hr₀ hc costU recv₀ arch values data polyCost polyRecv polyArch pdata hv₀ M hM hrcv hbc
  intro raw χ labels box Y D₁ hDM B₁ hB' hM' hD hB₁ rad bad hb hleft₀ cap hcost harch incl hf D₀ hbb₁ hM₀ _ Γ plane _
  intro P₀ lim precision₀ Y₀ σ₀ hM25 hML hprec htotal ht hraw hp₀ ee level archT archLift bound deg C₀ bb rightB hdM hmass
  have joint := stage (E:=E) (target:=some (budget+4+6)) (K:=(2:ℝ)^30*(2*d+2:ℕ)) (Cside:=Cside) (C:=C₁) (Base:=L)
    power S (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) model τ basis coord root hn expE conj L₀ p place recvHeight fw
    shift hshift τ.toRingHom ζ χ₀ hζ hroot hχ₀ hval hg axis letter small cut except hbad idx le_rfl
    hP hsize hside hC hloss hcut hsmall hletters hr₀ hc costU recv₀ arch values data polyCost polyRecv polyArch pdata hv₀
    precision₀ M (by unfold precision₀ Q484.Scales.precision; positivity) hM hrcv hbc incl x ht hraw hp₀
  obtain ⟨T, htT, corr, lift, hcorr, models, _, henvelope, _⟩ := joint
  refine ⟨T, htT, corr, lift, ?_⟩
  intro repl letters length H
  refine ⟨hcorr, henvelope, ?_⟩
  exact grid (F:=F) (H:=H) (length:=length) place L τ letters S models
#print axioms rank61ActualModels
end Q484.CompareFull.Split

