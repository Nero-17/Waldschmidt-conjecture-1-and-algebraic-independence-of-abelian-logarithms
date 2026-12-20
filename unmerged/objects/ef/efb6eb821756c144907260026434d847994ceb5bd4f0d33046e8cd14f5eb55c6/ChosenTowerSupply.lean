import Q484.HeightFull.RankStopTowerData
import Q484.HeightFull.RankStopTowerWindow
import Q484.HeightFull.ChosenTowerRows
import Q484.HeightFull.ChosenTowerCut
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
theorem chosenTowerSupply [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (A₀ cA cM α₁ : ℝ) (ha : 0 < α₁) (hex : 0 < exponent d (2*r))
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
    (hp : 1 ≤ p₁) (hv : 154 ≤ v₀) (s₀ : ℕ)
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
    (b₀ : ℕ) (hb : 2*r+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent d (2*r)) (hcut : 1 ≤ Ccut)
    (hC : C = 2*b₀+a₀+200) (hs : s₀ = 0) (hcM : cM = ((b₀+a₀+271:ℕ):ℝ))
    (hAeq : A = ((C+130:ℕ):ℝ))
    (h1 : IsIntegral ℤ Wbase.a₁) (h2 : IsIntegral ℤ Wbase.a₂)
    (h3 : IsIntegral ℤ Wbase.a₃) (h4 : IsIntegral ℤ Wbase.a₄) (h6 : IsIntegral ℤ Wbase.a₆)
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ J) (z₀ : I → ℚ)
    (source : (∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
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
    ∀ [Nonempty (↥(primesOverFinset place (𝓞 F)))],
    let V := ↥(primesOverFinset place (𝓞 F))
    ∀ (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r))))) 
    (hshift : ∀ v, ∃ T₀ : CoordinateAut (Col I (PairIndex I)) (m^(2*r)), shift v = orbitGridPerm ix T₀)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (bits D : ℕ) (G₁ M₁ : ℝ) (ii : F) (hii : τ ii = Complex.I) (hg : 0 ≤ G₁)
    (hdeg : ∀ u, (letter u).totalDegree ≤ D)
    (hdy : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (letter u).coeff j = (x:F)+(y:F)*ii)
    (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G₁)
    (hD₀ : (D:ℝ) ≤ (m:ℝ)*(smoothR m)^(b₀+7))
    (hG : G₁+bits*Real.log 2 ≤ (m:ℝ)*(smoothR m)^(b₀+7))
    (hr : ∀ t, ((root t).val.toMul : F) ^ N = 1)
    (hcoord : ∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j))
    (harch : ∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp M₁)
    (hj : (J₀:ℝ) ≤ precision α₁ m Δ*(smoothR m)^(b₀+14))
    (hm₀ : 0 ≤ M₁) (hm₁ : M₁ ≤ (smoothR m)^(b₀+2))
    (hf₀ : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ 1*(m:ℝ)^eF)
    [Nonempty (JetIndex d J₀)]
    (except : V → BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hbad : ∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r))))),
    let small := fun i => algebraMap ℚ F (z₀ i)
    let cut := ⌈Ccut*precision α₁ m Δ⌉₊
    let g₂ := algebraMap ℚ F (Wbase.c₄/12)
    let series := fun u => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ Wbase.b₂))) axis (letter u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    let P := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let point := chosenGeneratorPoint ix basis coord (fun a => ((root a).val.toMul : F))
    let poly := fun u y k => jetCut ((chosenPsiSeries ix row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let R₀ := smoothR m
    let costU := (m:ℝ)*R₀^(b₀+a₀+200)*R₀^70
    ∀ (ok : G → Prop) (entries : BoundedFrequency d m → G → (Fin d → ℕ) → F),
    let values := fun u y k => if ok y then entries u y k else 0
    ∀ (data : jetRowCosts p place J₀ (fun u (y : Fin d → ZMod N) k (_ : Unit) =>
      values u (Multiplicative.ofAdd y) k) R₀ c costU costU costU),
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
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (hf : aeval (projectMarks x) f = 0)
    [DecidablePred (pairedProlongation (F := F) L)]
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))],
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let lim := P₀*rad^(A-1)
    let precision₀ := Q484.Scales.precision α₁ m Δ
    let Y₀ := JetIndex d J₀ × G
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ₀ v (values u y j) - eval (incl v ∘ x)
        (MvPolynomial.map (σ₀ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*precision₀)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ₀ v (values u y j)‖ ≤ (2:ℝ)^recvHeight) →
    goal) → goal)) :
    rankStopTowerData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars := by
  subst A
  subst C
  subst cM
  subst s₀
  unfold rankStopTowerData
  filter_upwards [source, rankStopTowerWindow scale ha hα b₀ a₀ hb 0 Ccut hcut,
    chosenTowerRows ix row col p place Wbase W T₁ h1 h2 h3 h4 h6 hw₀ hflow n L₁ axis z₀ r b₀ hr hd scale eF 1 ha.le hcut,
    scale.m_top.eventually (chosenTowerCut (ρ:=Unit × P L₁) z₀ b₀ a₀ ha₀' Ccut),
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1)] with i give window rows cutoff hm hΔ
  run_tac do dbg_trace "LP_TACTIC 190"
  refine @fun nz nb goal use => ?_
  let F := ↥(fields i)
  run_tac do dbg_trace "LP_TACTIC 192"
  letI : NumberField F := towerNumberField L (fields i)
  run_tac do dbg_trace "LP_TACTIC 193"
  letI : IsGalois L F := towerGalois L (fields i)
  run_tac do dbg_trace "LP_TACTIC 194"
  letI : NeZero (seq i^(2*r)) := nz
  let τ := (τK.comp (fields i).val).restrictScalars ℚ
  run_tac do dbg_trace "LP_TACTIC 196"
  refine @give nz nb goal ?_
  run_tac do dbg_trace "LP_TACTIC 197"
  refine @fun nemp shift hshift letter bits D G₁ M₁ ii hii hg hdeg hdy hcoeff hD₀ hG hroot hcoord harch hj hm₀ hm₁ hf₀ jet except hbad ok entries data D₁ hDM B₁ hB' hM' hD hB₁ bad hbad' hleft incl hf dec Γ plane nn ht hraw => ?_
  run_tac do dbg_trace "LP_TACTIC 198"
  letI : Nonempty (↥(primesOverFinset place (𝓞 F))) := nemp
  run_tac do dbg_trace "LP_TACTIC 199"
  letI : Nonempty (JetIndex d (jetOrder (seq i))) := jet
  run_tac do dbg_trace "LP_TACTIC 200"
  letI : DecidablePred (pairedProlongation (F := F) L) := dec
  let m := seq i
  let Δ := Q484.Scales.degree b i (j i)
  let R := smoothR m
  let pack := Q484.Scales.precision α₁ m Δ
  let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
  let cut := ⌈Ccut*pack⌉₊
  let cost := (m:ℝ)*R^(b₀+a₀+200)*R^70
  let price := pack*R^(b₀+14)*R^(b₀+11)*R^70
  run_tac do dbg_trace "LP_TACTIC 209"
  have hbase : (m:ℝ) ≤ pack := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hΔ) (by positivity))
  run_tac do dbg_trace "LP_TACTIC 211"
  have hpack : pack ≤ P₀ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hΔ) (mul_le_mul_of_nonneg_left hα (by norm_num))) (Nat.cast_nonneg _)
  run_tac do dbg_trace "LP_TACTIC 213"
  have hcut' := cutoff pack hbase letter D G₁ hD₀
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg bits) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)).trans hG) hdeg hcoeff hcut
  run_tac do dbg_trace "LP_TACTIC 215"
  have hinc := mul_le_mul_of_nonneg_right hpack (pow_nonneg (smoothR_pos m).le a₀)
  run_tac do dbg_trace "LP_TACTIC 216"
  have letters := fun σ u => And.intro ((hcut'.2.2 σ u).1.trans hinc)
    ((hcut'.2.2 σ u).2.trans (Real.exp_le_exp.mpr hinc))
  run_tac do dbg_trace "LP_TACTIC 218"
  obtain ⟨hr₀,hc,hM,hu,harch₀,hcm,h25,hml,hpl,hcost,hcutD,hpoly⟩ := window
  run_tac do dbg_trace "LP_TACTIC 219"
  have paid := rows F (chosenTowerLabel Ext emb (β₀ i))
    (chosenTowerCoord (N:=m^(2*r)) (F:=F) Ext emb sec coef axisId)
    (fun a => ((roots i a).val.toMul : F)) letter (jetOrder m) bits M₁ τ.toRingHom ii hii D G₁ hg hdeg hdy
    hcoeff hD₀ hG hroot hcoord harch hj hm₀ hm₁ hf₀ a₀ c ok entries hr₀ hm data
  run_tac do dbg_trace "LP_TACTIC 223"
  exact @use ((m:ℝ)*R^(b₀+200)) nemp shift hshift L₁ axis letter (fun j => algebraMap ℚ F (z₀ j))
    cut except hbad (hcut'.1.trans hinc) hcut'.2.1 letters hr₀ hc cost cost cost
    (fun u y k => if ok y then entries u y k else 0) paid.1 price price price paid.2.1
    paid.2.2.2.1 ((m:ℝ)*R^(b₀+a₀+271)) hM paid.2.2.2.2.2.1 paid.2.2.2.2.2.2
    D₁ hDM B₁ hB' hM' hD hB₁ bad hbad' hleft hu harch₀ incl hf (cut+jetOrder m) hcm dec Γ plane nn
    h25 hml hpl hcost ht hraw paid.2.2.1 hcutD hpoly
#print axioms chosenTowerSupply
end Q484.CompareFull.Split
