import Q484.SignedFull.SingleMaskedBudgetOrbit28
import Q484.SignedFull.SinglePsiExtra23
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
local instance singleJointReal43AddCommGroup {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) := singleMaskedAdd23 d N
theorem singleJointReal43 [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁)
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
    {M : ℝ} (hM : 0 ≤ M) 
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
    (m:ℝ)*rad^25 ≤ M → M ≤ lim → precision₀ ≤ lim → 
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p / Real.log 2)⌉₊ + 1
    let archLift := (Fintype.card Y₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^level / (p:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p + Real.log (max 1 archLift)
    let places := ↥(primesOverFinset place (𝓞 F))
    let idx := (Fin k × β) × BoundedFrequency d m
    ∀ [Fintype (BoundedFrequency d m)] [Nonempty places] [Nonempty (JetIndex d J₀)]
    (recv recvHeight : ℝ)
    {Z₀ T₀ Y₁ : Type} [Fintype Z₀] [AddCommGroup Y₁] [Fintype Y₁] [DecidableEq Y₁]
    {D : ℕ} (perm : Fin D ≃ Col I J) (single : Fin d ≃ SingleCol I J)
    (field : Col I J → Z₀ → MvPolynomial Z₀ F) (pt : Y₁ → Z₀ → F)
    (terms : idx → ℕ → Finset T₀) (q : idx → ℕ → T₀ → MvPolynomial Z₀ F)
    (ind : idx → ∀ h, T₀ → Fin h → MarkParam I J) (coeffs : I → F)
    (lift₀ : G → Y₁) (sample : Finset G) (t : ℕ) (cost rv ar : ℝ),
    let cut := ⌈41*precision₀⌉₊
    let entry := fun u y l m => (jetCut
      ((chosenPsiSeries perm row col field (pt y) (terms u) (q u) (ind u) l).layer coeffs) cut).coeff m
    let poly := fun u y => rank61SingleSymbolic perm single row col field (pt (lift₀ y))
      (chosenPsiCut (terms u) (q u) (ind u) coeffs cut)
    let loss := Real.log (((J₀+1)^D : ℕ):ℝ)
    let bits := ⌈(ballThreshold F + sample.card * (cost + loss)) / Real.log 2⌉₊
    let price := max ((bits:ℝ) * Real.log 2 + cost + loss)
      (max (bits:ℝ) (max rv (ar + loss / Real.log 2)))
    let archT := (2:ℝ)^price
    sample.Nonempty → t^2 ≤ sample.card → rad^31 ≤ (t:ℝ) →
    costL + 2*price ≤ lim →
    jetRowCosts p place J₀ entry rad 0 cost rv ar →
    ∀
    (keep : places → Multiplicative X₀ → Prop) (except₀ : places → Finset G)
    (aligned : places → Equiv.Perm (Fin d → ZMod N) → Prop),
    0 ≤ recvHeight → 0 ≤ precision₀ →
    recv ≤ M → recvHeight + rad^192 ≤ M →
    jetRowCosts p place J₀ (fun u y j (_ : Unit) => val u y j) rad c costL recv archL →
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
  filter_upwards [singleMaskedBudgetOrbit28 row col r f a b j seq d power budget C₁ E Cside run scale hr hd c C eF 0 BF A₀ cA cM α₁ ha hA ix p hc₀ ha' hA'] with i run₀
  intro m Δ archM W₀ Base _ _ place _ _ _ L _ _ _ E₀ _ _ x F _ _ _ _ _ _ _ _ nz nb ii hii hfield τ hτ
  intro k N β J₀ J₁ G M₀ S h U₀ hs hsample P₁ full phase hq ζ χ₀ hχ₀ hval val X₀ pull valid ok raw χ labels box Y
  intro D₁ hζ hDM B₁ hB' hM' hD hB₁ hroot rad bad hb hleft₀
  intro small costL archL hcost harch incl hf D₀ M hM hbb₁ hM₀ _ fw Γ plane _
  intro P₀ lim precision₀ Y₀ σ₀ hM25 hML hP ee level archLift
  intro places idx _ _ _ recv₁ recvHeight Z₀ T₀ Y₁ _ _ _ _ D perm single field pt terms q ind coeffs lift₀ sample t cost rv ar
  intro cut entry poly loss bits price archT hsamp ht ht₁ hc hentry keep except₀ aligned hv hpos hsize₀ hbc fees
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hball : ballThreshold F + sample.card * (cost + loss) ≤ bits * Real.log 2 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hcost₀ : 0 ≤ cost := by
    obtain ⟨_,_,B₀,_,_,_,b₀,a₀,A₀',budget,_,_,_,_,_,_,_,_,_,_,_,_,hA₀',_,_,ha₀',hb₀',_,_,bound,_,_⟩ := hentry
    have hbudget : 0 ≤ budget := by
      apply le_trans _ (hb₀' ∅)
      simp only [coefficientCost, Finset.sum_empty, zero_add, add_zero]
      apply Finset.sum_nonneg
      intro w _
      have := ha₀' w
      positivity
    simp only [pow_zero,Real.log_one,zero_div,add_zero] at bound
    exact le_trans (by positivity) bound
  have pdata := singlePsiExtra23 perm single row col field pt terms q ind coeffs cut J₀ p place
    rad cost rv ar hentry lift₀ sample t bits price hsamp ht ht₁ hcost₀ hball
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  exact run₀ place L x ii hii hfield τ hτ M₀ S hs hsample ζ χ₀ hχ₀ hval val pull valid D₁ hζ hDM hB' hM' hD hB₁
    hroot hb hleft₀ hcost harch incl hf D₀ (polyArch:=price) (polyCost:=price) hM hbb₁ hM₀ fw plane hM25 hML hP hc
    recv₁ recvHeight price poly keep except₀ aligned hv hpos hsize₀ hbc fees pdata
#print axioms singleJointReal43
end Q484.CompareFull.Split

