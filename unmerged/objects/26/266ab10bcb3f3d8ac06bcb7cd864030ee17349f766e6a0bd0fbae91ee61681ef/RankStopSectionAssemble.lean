import Q484.HeightFull.ChosenTowerGeoInputsWide
import Q484.HeightFull.ChosenTowerInputs
import Q484.HeightFull.ChosenTowerLocal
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

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.IntegralTorus Q484.HeightFull
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
def rankStopSectionRawInputs [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d c eF b₀ a₀ : ℕ) (A₀ α₁ : ℝ)
    (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime] (A₁ : ℕ)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (n : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {K : Type} [Field K] [Algebra L K]
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (Ccut : ℝ)
    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : ∀ i, killedBy (seq i^(2*r)) (Ab.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ J) (z₀ : I → ℚ)
    : Prop :=
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let W₀ := (m:ℝ)*(smoothR m)^((2*b₀+a₀+200+130:ℕ):ℝ)
    let F := ↥(fields i)
    letI : NumberField F := towerNumberField L (fields i)
    letI : IsGalois L F := towerGalois L (fields i)
    letI : Fintype (F ≃ₐ[L] F) := Fintype.ofFinite _
    let τ := (τK.comp (fields i).val).restrictScalars ℚ
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)],
    ∀ goal : Prop, (
    let k := 2*r
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ)*smoothR m^20⌉₊
    let G := Multiplicative (Fin d → ZMod N)
    let M₀ := M i
    let S := sub i
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let phase := (divisionQ : Fin k × β → G → Fin d → ZMod N)
    let hq : ∀ a, Function.Bijective (phase a) := divisionQ_bijective
    let χ₀ := chars i
    let root := roots i
    let basis := chosenTowerLabel Ext emb (β₀ i)
    let coord := chosenTowerCoord (N:=N) (F:=F) Ext emb sec coef axisId
    let recvHeight := (m:ℝ)*(smoothR m)^(b₀+200)

    let V := ↥(primesOverFinset place (𝓞 F))
    ∀ (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (bits D : ℕ) (G₁ : ℝ) (ii : F) (hii : τ ii = Complex.I) (hg : 0 ≤ G₁)
    (hdeg : ∀ u, (letter u).totalDegree ≤ D)
    (hdy : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (letter u).coeff j = (x:F)+(y:F)*ii)
    (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G₁)
    (hD₀ : (D:ℝ) ≤ (m:ℝ)*(smoothR m)^(b₀+7))
    (hG : G₁+bits*Real.log 2 ≤ (m:ℝ)*(smoothR m)^(b₀+7))
        (except : V → BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hbad : ∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r))))),
    let small := fun i => algebraMap ℚ F (z₀ i)
    let g₂ := algebraMap ℚ F (Wbase.c₄/12)
    let point := chosenGeneratorPoint ix basis coord (fun a => ((root a).val.toMul : F))
    let R₀ := smoothR m
    let costU := (m:ℝ)*R₀^(b₀+a₀+200)*R₀^70
    ∀ (ok : G → Prop) (good : ∀ v u y, y ∉ except v u → ok y) (t : I → F)
    (u₀ : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → J → Bool → F),
    let entries := fun u (y : G) => letterCoeff (letter u)
      (rawPsiCoord (point y) n g₂ small t row col ix (u₀ y.toAdd) (tor y.toAdd) axis)
    let values := fun u y k => if ok y then entries u y k else 0
    ∀ (data : jetRowCosts p place J₀ (fun u (y : Fin d → ZMod N) k (_ : Unit) =>
      values u (Multiplicative.ofAdd y) k) R₀ c costU costU costU),
    let raw := fun u => productJet J₀ (values u)
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v),
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    ∀ (D₀ : V → Type) [∀ v, NontriviallyNormedField (D₀ v)] [∀ v, CharZero (D₀ v)]
      [∀ v, CompleteSpace (D₀ v)] [∀ v, IsUltrametricDist (D₀ v)] [∀ v, NormedAlgebra ℚ_[p] (D₀ v)]
      (ρ : ∀ v, receiveField F p place v →+* D₀ v) (hρ : ∀ v a, ‖ρ v a‖ = ‖a‖),
    let σ := fun v => (ρ v).comp (σ₀ v)
    let z := fun v => ρ v ∘ (incl v ∘ x)
    (¬ p ∣ N) →
    (J₀:ℝ) ≤ (m:ℝ)*(smoothR m)^(b₀+7) →
    (∀ v i, ‖σ v (small i)‖ * (p:ℝ)^6 < 1 ∧ σ v (small i) ≠ 0) →
    (∀ v j, ‖z v (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹) →
    (∀ v i, ‖σ v (small i)‖ ≤ ((p:ℝ)^25)⁻¹) →
    (∀ v i, ‖z v (.inr i)‖ ≤ (p:ℝ)^A₁) →
    (∀ v, ∃ (ok' : G → Prop) (except' : BoundedFrequency d m → Finset G),
      (∀ u, (except' u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G) ∧
      (∀ u y, y ∉ except' u → ok y ∧ ok' y) ∧
      chosenTowerLocal p ix basis coord root (σ v) n (z v) g₂
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ Wbase.b₂)))
      small t (fun y => ok' (Multiplicative.ofAdd y)) u₀ tor) →
    goal) → goal

theorem rankStopSectionAssemble [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d c eF b₀ a₀ : ℕ) (A₀ α₁ : ℝ)
    (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime] (A₁ : ℕ)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (n : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {K : Type} [Field K] [Algebra L K]
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (Ccut : ℝ)
    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : ∀ i, killedBy (seq i^(2*r)) (Ab.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ J) (z₀ : I → ℚ)
    {Γ : Type} (plane : PlanarInput Γ)
    (hf : aeval (projectMarks x) f = 0)
    (V₁ : Matrix (Fin d) (Fin d) ℂ)
    (bound : ∀ᶠ i in atTop,
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let V := ↥(primesOverFinset place (𝓞 F))
      let m := seq i
      let U := fun _ : Fin (2*r) => M i
      let D₁ := fun _ : Fin (2*r) => V₁
      let B₁ := (m:ℝ)
      (∀ a, D₁ a * U a = 1) ∧ 1 ≤ B₁ ∧
      (∀ a i j, ‖U a i j‖ ≤ B₁) ∧ (∀ a i j, ‖D₁ a i j‖ ≤ B₁) ∧
      B₁ ≤ (m:ℝ)^A₀ ∧ aeval (projectMarks x) f = 0 ∧ Nonempty V ∧
      Nonempty (V × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ)) ∧
      Nonempty (JetIndex d (jetOrder m)))
    (prices : ∀ᶠ i in atTop,
      let m := seq i
      let N := m^(2*r)
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let Δ := Q484.Scales.degree b i (j i)
      let J₀ := jetOrder m
      let M₁ := (smoothR m)^2
      let coord := chosenTowerCoord (N:=N) (F:=F) Ext emb sec coef axisId
      let root := roots i
      (∀ t, ((root t).val.toMul : F) ^ N = 1) ∧
      (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) ∧
      (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp M₁) ∧
      (J₀:ℝ) ≤ precision α₁ m Δ*(smoothR m)^(b₀+14) ∧
      0 ≤ M₁ ∧ M₁ ≤ (smoothR m)^(b₀+2) ∧
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ 1*(m:ℝ)^eF)
    (source : rankStopSectionRawInputs row col r f a b j seq d c eF b₀ a₀ A₀ α₁ ix p A₁ Wbase W T₁ n place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars L₁ axis z₀) :
    chosenTowerGeoInputsWide row col r f a b j seq d c eF b₀ a₀ A₀ α₁ ix p A₁ Wbase W T₁ n place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars L₁ axis z₀ := by
  filter_upwards [source,bound,prices] with i give h p₀
  refine @fun nz nb goal use => ?_
  obtain ⟨hDM,hB,hM,hD,hB₁,_,nemp,nn,jet⟩ := h
  obtain ⟨hr,hcoord,harch,hj,hm₀,hm₁,hf₀⟩ := p₀
  refine @give nz nb goal ?_
  refine @fun letter bits D G₁ ii hii hg hdeg hdy hcoeff hD₀ hG except hbad ok good t u₀ tor data
    bad hb hleft incl D₀ normD charD compD ultraD algD ρ hρ hN hj₀ hc hz hsmall hright geom => ?_
  exact @use nemp letter bits D G₁ ((smoothR (seq i))^2) ii hii hg hdeg hdy hcoeff hD₀ hG
    hr hcoord harch hj hm₀ hm₁ hf₀ jet except hbad ok good t u₀ tor data
    (fun _ => V₁) hDM (seq i : ℝ) hB hM hD hB₁ bad hb hleft incl hf (Classical.decPred _) Γ plane nn
    D₀ normD charD compD ultraD algD ρ hρ hN hj₀ hc hz hsmall hright geom
#print axioms rankStopSectionAssemble
end Q484.CompareFull.Split
