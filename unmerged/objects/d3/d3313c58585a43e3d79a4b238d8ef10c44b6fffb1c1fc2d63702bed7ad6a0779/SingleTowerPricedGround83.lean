import Q484.SignedFull.SingleTowerActualGround83
import Q484.SignedFull.Rank61SingleDyadicGround83
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Q484.Height.MarkedProjection Q484.Main Filter
open scoped Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] 
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (H i)] [∀ i, IsEmpty (H i)]
    {r d d₀ : ℕ}
local notation "J" => PairIndex I
set_option synthInstance.maxSize 8192
noncomputable section
open Q484.Signed.Direct Q484.HeightDisk
local instance diagPricedGroundEq83 : DecidableEq (PairIndex I) := inferInstance
open Q484.HeightFull Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
open NumberField IsDedekindDomain Q484.Division
open scoped NumberField
theorem rank83GroundFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

theorem rank83SingleTowerPricedGround {marks : I → Type} [∀ i,Fintype (marks i)] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (e : Fin d ≃ SingleCol I J) (idx : Fin d₀ ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (u v : ℕ)
    (n : ℕ) (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : 41 ≤ u) (hv : 154 ≤ v)
    (side : ((u+v+50:ℕ):ℝ) ≤ Cside) (cost : ((u+v+50:ℕ):ℝ) ≤ C)
    (E₀ : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E₀ W) (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E₀ W))
    {A₀ : PsiAxis I → Type} [∀ i, Fintype (A₀ i)] (axis : Sigma A₀ ≃ J)
    {L₀ : Type} [Field L₀] [NumberField L₀] (z₀ : I → L₀) (b₀ a₀ : ℕ) (h₁ : b₀+8 ≤ a₀) (h₂ : a₀+4 ≤ u)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {α Ccut : ℝ} (hα : 0 ≤ α) (hα' : α ≤ exponent d (2*r)) (hc₀ : 1 ≤ Ccut)
    {A : AbelianVariety L₀}
    {Ext : VectorExtension A} {emb : A.variety.left ⟶ space (Fin 3) L₀} [IsClosedImmersion emb]
    {sec : ∀ i, standardObject A emb i ⟶ Ext.total}
    (deg : Ext.degree = 1) (c : L₀) (k : Fin Ext.degree) (hnc : c ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap A emb i)
    (g : L₀) (hg₂ : algebraMap ℚ L₀ (E₀.c₄/12) = g)
    (data : ∀ σ : L₀ →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical Ext emb sec c g)
    (analytic : ∀ σ : L₀ →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 L₀)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (eF : ℕ) (BF : ℝ)
    (h1 : IsIntegral ℤ E₀.a₁) (h2 : IsIntegral ℤ E₀.a₂) (h3 : IsIntegral ℤ E₀.a₃)
    (h4 : IsIntegral ℤ E₀.a₄) (h6 : IsIntegral ℤ E₀.a₆) (hdim : 1 ≤ d₀)
    (loss : target.elim 2 (fun t => max (E+3) t + 4) ≤ (u:ℝ)) :
    let U := fun s : L₀ →ₐ[ℚ] ℂ => letI := s.toRingHom.toAlgebra
      (twistPeriods (data s.toRingHom).Λ (data s.toRingHom).quasi).adjugate
    ∃ hτ : ∀ s, (U s).det ≠ 0,
    let Ω := fun s => canonicalFrame (U s) (hτ s)
    ∃ power : ℕ, ∀ᶠ i in atTop, let m := seq i
    let D := (Δ i:ℝ)
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈(Q484.Scales.X m)^3⌉₊)],
    let N := m^(2*r)
    let R := smoothR m
    let Y := Multiplicative (Fin d → ZMod N)
    (2:ℝ)^30 * (2*d+2:ℕ) ≤ K →
    ∀ {F G₀ : Type} [Field F] [NumberField F] [Algebra L₀ F] [IsScalarTower ℚ L₀ F] [AddCommGroup G₀]
      (σ₀ : F →ₐ[ℚ] ℂ) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N),
    let B₀ := A.pointsOver F
    let B := killedBy N (Ext.ambientPoints F)
    let β := chosenTowerLabel Ext emb β₀
    let coord := chosenTowerCoord (N:=N) (F:=F) Ext emb sec c k
    (∀ v, Ext.project _ (β.symm v).val.val = (β₀.symm v).val) ∧
    ∀ (R₀ Q : G₀) (hQ : N • Q = R₀) (basis : killedBy N G₀ ≃+ TorsionCoords I N)
      (base : G₀ →+ (I → B₀)) (mark : ∀ i, marks i → B₀)
      (coords : ∀ z, (basis z).1 = coordinateKilledBy N I β₀ (torsionProjection N base z)),
    let mult : N • (n • Q) = n • R₀ := (smul_comm N n Q).trans (congrArg (n • ·) hQ)
    let ok := singleNodeRows e (n • R₀) (n • Q) mult basis β₀ (manyNodeDoubleGood base mark)
    let proj := fun i => (Pi.evalAddMonoidHom (fun _ : I => B₀) i).comp base
    ∃ (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N))
      (chart arch : Finset Y),
      σ₀ ζ = ZMod.stdAddChar (1:ZMod N) ∧ ζ^N = 1 ∧ Function.Injective χ ∧
      (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      ((root ((changeRoot σ₀).symm 1)).val.toMul : F) = ζ ∧
      (∀ t, ((root t).val.toMul : F)^N = 1) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
        Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      (∀ y, y ∈ chart ↔ ¬ok y.toAdd) ∧
      chart.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card Y ∧ (∀ y ∉ chart, ok y.toAdd) ∧
      chart ⊆ arch ∧ (arch \ chart).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
      arch.card * ⌊R⌋₊^40 ≤ Fintype.card Y ∧
      (∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (δ : ZMod N ≃+ ZMod N),
        ∀ y ∉ arch, ∀ i, chosenGeneratorBase β'
          (chosenBasisChange β β' δ ((y.toAdd ∘ e.symm) ∘ collapseCol)) i ≠ 0) ∧
      (∀ {K C : Type} [AddCommGroup C]
        [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
        (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
        (hpN : ¬ p ∣ N) (P : B₀ →+ C) (inj : Function.Injective P)
        (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
        (size : Nat.card {a : C // N • a = 0} = N^2)
        (small : ∀ i, base R₀ i ∈ D.comap P),
      ∃ except : Finset Y, chart ⊆ except ∧
        except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
        ∀ y ∉ except, ∀ i, rankArchTorusRow (proj i) (D.comap P)
          (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0) ∧
    ∃ labels : (F →ₐ[ℚ] ℂ) → (killedBy N B ≃+ ZMod N × ZMod N),
    let g₂ := algebraMap ℚ F (E₀.c₄/12)
    let diagMap := e.symm ∘ collapseCol ∘ idx
    let point := fun t : Y => chosenGeneratorPoint idx β coord (fun b => ((root b).val.toMul : F))
      (Multiplicative.ofAdd (t.toAdd ∘ diagMap))
    ∀ (letter : ((Fin (2*r) × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m) →
        MvPolynomial (Unit × P A₀) F) (D₀ bits : ℕ) (G : ℝ),
      (∀ t, (letter t).totalDegree ≤ D₀) →
      (∀ (ψ : F →+* ℂ) t j, ‖ψ ((letter t).coeff j)‖ ≤ Real.exp G) →
      (D₀:ℝ) ≤ (m:ℝ)*R^(b₀+7) → G + (bits:ℝ)*Real.log 2 ≤ (m:ℝ)*R^(b₀+7) →
    let ξ := scalarSeries (longX W⁻¹ T E₀.b₂)
    let cut := ⌈Ccut*precision α m (Δ i)⌉₊
    let series := fun b w => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) ξ) axis (letter (b,w))
    let q := fun b w => chosenPsiCut (chosenTotalTerms (series b w)) (chosenTotalCoeff (series b w))
      chosenTotalIndex (fun j => algebraMap L₀ F (z₀ j)) cut
    let left := fun b w => productJet (jetOrder m) (fun y : Y =>
      rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂) (point y) (q b w))
    (∀ [Nonempty ↥(primesOverFinset place (𝓞 F))] (ii : F), σ₀ ii = Complex.I →
      0 ≤ G → (∀ t j, ∃ a b : ℤ, (2:F)^bits * (letter t).coeff j = (a:F)+(b:F)*ii) →
      (∀ b, N • b = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord b j)) →
      ∀ M : ℝ, (∀ (ψ : F →+* ℂ) b, N • b = 0 → ∀ j, ‖ψ (coord b j)‖ ≤ Real.exp M) →
      (jetOrder m : ℝ) ≤ precision α m (Δ i)*R^(b₀+14) → 0 ≤ M → M ≤ R^(b₀+2) →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
      jointEnvelope (K:=F) (fun z => ∃ b w i j l, (left b w i j).coeff l = z)
        (precision α m (Δ i)*R^(b₀+14)*R^(b₀+11)*R^70 + Real.log (((jetOrder m+1)^d₀ : ℕ) : ℝ))) ∧
    ∀ (σ : F →ₐ[ℚ] ℂ),
    let s := (σ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
    ∀ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m^5) (x : MarkParam I J → Fin L) (cop : n.Coprime N),
    let node := fun i => gridNode F (x i)
    let act := rank61SingleAct (I:=I) β (labels σ) (changeRoot σ) n cop
    let hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ (Ω s) (U s) (hτ s))).submatrix e e)ᵀ
    let h₀ := fun j : Fin (2*r) → Fin d => eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b w => (left b w).map (eval node)) := by
  intro U
  obtain ⟨hτ,power,models⟩ := rank83SingleTowerActualGround (marks:=marks) (E:=E) (target:=target) (K:=K)
    e idx row col f a u v n hn hd hr hu hv side cost E₀ W T hw hflow axis z₀ b₀ a₀ h₁ h₂ scale hα hα' hc₀
    deg c k hnc hs g hg₂ data analytic loss
  have fees := rank61SingleDyadicGround83 e idx row col p place (n:ℚ) E₀ W T h1 h2 h3 h4 h6 hw hflow n
    A₀ axis z₀ r b₀ hr hdim scale eF BF hα hc₀
  refine ⟨hτ,power,?_⟩
  filter_upwards [models,fees] with i run paid
  intro m D nz ne N R Y hK F G₀ _ _ _ _ _ σ₀ root β₀ B₀ B β coord
  have stage := run (G₀:=G₀) hK σ₀ root β₀
  refine ⟨stage.1,?_⟩
  intro R₀ Q hQ basis base mark coords mult ok proj
  obtain ⟨ζ,χ,changeRoot,chart,arch,hζ,hroot,hχ,hval,hsame,ht,hrr,hchart,hb₀,valid,sub,count,fee,good,recv,localModel⟩ :=
    stage.2 R₀ Q hQ basis base mark coords
  choose labels hlabels using localModel
  refine ⟨ζ,χ,changeRoot,chart,arch,hζ,hroot,hχ,hval,hsame,ht,hrr,hchart,hb₀,valid,sub,count,fee,good,recv,labels,?_⟩
  intro g₂ diagMap point letter D₀ bits G hdeg hcoeff hD hG ξ cut series q left
  constructor
  · intro _ ii hii hg dy integral M size hJ hM hM' field
    letI : Finite (BoundedFrequency d m) := rank83GroundFiniteFreq d m
    letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
    have bounds := paid F β coord (fun b => ((root b).val.toMul : F)) letter (jetOrder m)
      bits M σ₀.toRingHom ii hii D₀ G hg hdeg dy hcoeff hD hG ht integral size hJ hM hM' field
    simp only [map_natCast] at bounds
    apply jointWithZero bounds
    rintro _ ⟨b,w,i,j,l,rfl⟩
    exact Or.inr ⟨(b,w),i,j,l,rfl⟩
  intro σ s L hl hL x cop
  exact hlabels σ L hl hL x cop letter D₀ bits G hdeg hcoeff hD hG
#print axioms rank83SingleTowerPricedGround
end
end Q484.CompareFull.Split


