import Q484.SignedFull.SingleMaskedCountModels26
import Q484.SignedFull.SingleMaskedLocal23
import Q484.SignedFull.SingleMaskedGroup23
import Q484.SignedFull.ChosenLetterOrbitRows22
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
local instance singleMaskedBudgetOrbit28AddCommGroup {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) := singleMaskedAdd23 d N
theorem singleMaskedBudgetOrbit28 [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF s₀ : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁)
    (hA : 0 ≤ A₀) (ix : Fin d → Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) :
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
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
    let phase := (divisionQ : Fin k × β → G → Fin d → ZMod N)
    let hq : ∀ a, Function.Bijective (phase a) := divisionQ_bijective
    ∀ (ζ : F) (χ₀ : G → G →* Fˣ)
    (hχ₀ : Function.Injective χ₀) (hval : ∀ x y, (χ₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (val : (Fin k × β) × BoundedFrequency d m → G → (Fin d → ℕ) → F)
    {X₀ : Type} (pull : (Fin d → ZMod N) → X₀) (valid : X₀ → Prop),
    let ok := fun y : G => valid (pull y.toAdd)
    let raw := fun u => productJet J₀ (fun y j => if ok y then val u y j else 0)
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw (r,u)).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    ∀ {costL archL : ℝ},
    costL ≤ small*Real.log 2 → archL ≤ small →
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (hf : aeval (projectMarks x) f = 0) (D₀ : ℕ)
    {M polyCost polyArch : ℝ} (hM : 0 ≤ M) 
    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))],
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let lim := P₀*rad^(A-1)
    let precision₀ := Q484.Scales.precision α₁ m Δ
    let Y₀ := JetIndex d J₀ × G
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    (m:ℝ)*rad^25 ≤ M → M ≤ lim → precision₀ ≤ lim → costL + 2*polyCost ≤ lim →
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let costT := 2*polyCost
    let archLift := (Fintype.card Y₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^level / (p:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p + Real.log (max 1 archLift)
    let places := ↥(primesOverFinset place (𝓞 F))
    let idx := (Fin k × β) × BoundedFrequency d m
    ∀ [Fintype (BoundedFrequency d m)] [Nonempty places] [Nonempty (JetIndex d J₀)]
    (recv recvHeight polyRecv : ℝ)
    (poly : idx → G → (Fin d → ℕ) → MvPolynomial (MarkParam I J) F)
    (keep : places → Multiplicative X₀ → Prop) (except₀ : places → Finset G)
    (aligned : places → Equiv.Perm (Fin d → ZMod N) → Prop),
    0 ≤ recvHeight → 0 ≤ precision₀ →
    recv ≤ M → recvHeight + rad^192 ≤ M →
    jetRowCosts p place J₀ (fun u y j (_ : Unit) => val u y j) rad c costL recv archL →
    jetRowCosts p place J₀ (fun u y j l => (poly u y j).coeff l) rad s₀ polyCost polyRecv polyArch →
    (∀ v, (except₀ v).card * ⌊rad⌋₊^40 ≤ Fintype.card G) →
    (∀ v y, y ∉ except₀ v → keep v (Multiplicative.ofAdd (pull y.toAdd)) ∧ valid (pull y.toAdd)) →
    (∀ v, ∃ sh : Equiv.Perm (Fin d → ZMod N), aligned v sh ∧ ∀ u y,
      keep v (Multiplicative.ofAdd (pull y)) → valid (pull y) →
      ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ₀ v (val u (Multiplicative.ofAdd y) j) - eval (incl v ∘ x)
        (MvPolynomial.map (σ₀ v) (poly u (Multiplicative.ofAdd (sh y)) j))‖ ≤ (2:ℝ)^(-40*precision₀) ∧
      ‖σ₀ v (val u (Multiplicative.ofAdd y) j)‖ ≤ (2:ℝ)^recvHeight) →
    (∀ u y j, (∑ t, j t) ≤ J₀ → (poly u y j).totalDegree ≤ D₀) →
    let move := fun (sh : places → Equiv.Perm (Fin d → ZMod N)) (v : places) =>
      (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)).trans ((sh v).trans Multiplicative.ofAdd)
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f a)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    (∀ sh, (∀ v, aligned v (sh v)) →
      ∀ v : places, ∀ γ : F ≃ₐ[L] F, ∀ {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      let y := fun i => gridNode F (node i)
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
        Four (relabelGroup g S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        LocalModel (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)) Cside C₁ g direction
          (orbitEmbedding τ γ).toRingHom phase χ
          (fun u => MvPolynomial.eval y (coefficients row col r f a F (ix ∘ u))) ζ
          (fun t u => (waveShear (productPerm d J₀ (move sh v)) (productJet J₀ (poly (t,u)))).map (MvPolynomial.eval y))) →
    (deg:ℝ) ≤ archM →
    Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) rightB) ≤ (2:ℝ)^archM →
    ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x m Δ (2*(gridZ m)⁻¹) := by
  filter_upwards [chosenRightOrbitRows22 row col r f a b j seq d power budget C₁ E Cside run scale hr hd c C eF BF A₀ cA cM α₁ ha hA,
    chosenStageLetterBudgetRows22 ix row col r f a scale (by omega) hd hc₀ eF p (Fact.out : p.Prime).one_lt BF ha' hA',
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (8+2*(c:ℝ)+4*(s₀:ℝ)))] with i recv pay hrad₀
  intro m Δ archM W₀ Base _ _ place _ _ _ L _ _ _ E₀ _ _ x F _ _ _ _ _ _ _ _ nz nb ii hii hfield τ hτ
  intro k N β J₀ J₁ G M₀ S h U₀ hs hsample P₁ full phase hq ζ χ₀ hχ₀ hval val X₀ pull valid ok raw χ labels box Y
  intro D₁ hζ hDM B₁ hB' hM' hD hB₁ hroot rad bad hb hleft₀
  intro small costL archL hcost harch incl hf D₀ M polyCost polyArch hM hbb₁ hM₀ _ fw Γ plane _
  intro P₀ lim precision₀ Y₀ σ₀ hM25 hML hP hc ee level archT archLift
  intro places idx _ _ _ recv₁ recvHeight polyRecv poly keep except₀ aligned hv hpos hsize₀ hbc fees pdata count good paid hp
  intro move B deg C₀ bb rightB source hdM hsize
  change 8+2*(c:ℝ)+4*(s₀:ℝ) ≤ rad at hrad₀
  have hr8 : 8 ≤ rad := by linarith only [hrad₀, Nat.cast_nonneg (α:=ℝ) c, Nat.cast_nonneg (α:=ℝ) s₀]
  have hrad : 2 ≤ rad := by linarith only [hr8]
  have hc₁ : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ rad := by linarith only [hrad₀]
  have hs₀ : (s₀:ℝ) ≤ rad^64 := by
    have h : (s₀:ℝ) ≤ rad := by linarith only [hrad₀, Nat.cast_nonneg (α:=ℝ) c, Nat.cast_nonneg (α:=ℝ) s₀]
    exact h.trans (le_self_pow₀ (by linarith only [hr8]) (by decide))
  let enum : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d :=
    Fintype.equivOfCardEq (by simp only [β, Fintype.card_fin, Fintype.card_prod])
  let n := d^k*full.card
  let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
  let except := fun v (_ : idx) => except₀ v
  let deleted := Fintype.card (JetIndex d J₀) * (Fintype.card G / ⌊rad⌋₊^40)
  let repl := fun (shift : places → Equiv.Perm G) (T : Matrix Y₀ Y₀ F) (lift : places → idx → Matrix Y₀ Y₀ F) (v : places) (u : idx) =>
    eraseRows (Finset.univ ×ˢ except v u) (waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))) *
      (waveShear (productPerm d J₀ (shift v)) T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) +
      (lift v u).map MvPolynomial.C
  let localModels := (fun (shift : places → Equiv.Perm G) (T : Matrix Y₀ Y₀ F) (lift : places → idx → Matrix Y₀ Y₀ F) =>
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun r u => repl shift T lift w (r,u))
      (fun v => coefficients row col r f a F (ix ∘ v)) χ ζ phase
    (∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H n (m^(2*r)) (gridS (2*r) m)))
  have models : ∀ sh, (∀ v, aligned v (sh v)) → ∀ (T : Matrix Y₀ Y₀ F) (lift : places → idx → Matrix Y₀ Y₀ F), ((1 - T).rank : ℝ) * rad^31 ≤ (Fintype.card Y₀ : ℝ) * (2 * (s₀:ℝ)) →
      (∀ v u, ((lift v u).rank : ℝ) * rad^31 ≤ (deleted:ℝ) * rad^31 + (Fintype.card Y₀ : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) →
      localModels (move sh) T lift := by
    intro sh ha T lift ht hl
    exact singleMaskedCountModels26 (c:=c) (s₀:=s₀) (K:=(2:ℝ)^30*(2*d+2:ℕ))
      (fun γ : F ≃ₐ[L] F => (orbitEmbedding τ γ).toRingHom) phase χ ζ
      (fun v => productPerm d J₀ (move sh v)) (fun t u => productJet J₀ (poly (t,u)))
      (fun u => coefficients row col r f a F (ix ∘ u)) hr8 hc₁ T ht except₀ count lift hl
      (by unfold k; omega) S hs enum hq (fun _ => hχ₀) (source sh ha)
  obtain ⟨sh, halign, ok₁, count₁, err₁, size₁⟩ :=
    singleMaskedLocal23 σ₀ (fun v => incl v ∘ x) pull valid keep except₀ rad precision₀ recvHeight
      (fun u y => val u (Multiplicative.ofAdd y)) (fun u y => poly u (Multiplicative.ofAdd y))
      aligned count good paid
  let shift := move sh
  have outside : ∀ v u (y : G), y ∉ except v u →
      y.toAdd ∉ (except₀ v).map (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)).toEmbedding := by
    intro v u y hy h
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h
    exact hy ((Multiplicative.toAdd.injective he : w = y) ▸ hw)
  obtain ⟨T, _, corr, lift, hU, model, hleft, env, joint⟩ :=
    singleMaskedGroup23 (N₀:=N) (d:=d) (r:=r) (β:=β) p place recvHeight fw rad hrad c s₀ hs₀ costL recv₁ archL
      val ok fees row col poly polyCost polyRecv polyArch pdata hv precision₀ M hpos hM hsize₀ hbc
      incl x shift except (fun v u y hy => ok₁ v u y.toAdd (outside v u y hy)) (fun v _ => count v)
      (fun v u y hy j hj => err₁ v u y.toAdd (outside v u y hy) j hj)
      (fun v u y hy j hj => size₁ v u y.toAdd (outside v u y hy) j hj) hp (localModels shift) (models sh halign)
  let letters := fun w => modelReplacement labels full m J₁ J₀ (fun r u => repl shift T lift w (r,u))
      (fun v => coefficients row col r f a F (ix ∘ v)) χ ζ phase
  let coeff := movingDirection β (fun v : Fin k → Fin d => pureCoordinates k (direction I J F) (ix ∘ v))
  let right := jetRight χ phase full J₁ J₀ coeff ζ labels m
  let Z := singleLetters box (Subtype labels) (fun r t => raw (r,t) * corr) right
  obtain ⟨den,hdeg,hclear,hne,hdegree,hmass,pair,hnorm⟩ :=
    pay (polyArch:=polyArch) hfield hM25 hML hP hc σ₀ incl x raw corr (repl shift T lift) D₀ S χ₀ ζ hf hroot hχ₀ joint Z (fun _ => rfl) hdM hsize
  exact recv p place L x ii hii hfield τ hτ ix M₀ S hs hsample ζ χ₀ hχ₀ hval raw corr D₁ hζ hDM hB' hM' hD hB₁
    hroot hb hleft₀ env hleft hU hcost harch incl letters hdeg hclear hne M hM hdegree hmass hbb₁ hM₀ pair fw hnorm plane model
#print axioms singleMaskedBudgetOrbit28
end Q484.CompareFull.Split









