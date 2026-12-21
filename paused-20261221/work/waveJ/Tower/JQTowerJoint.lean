import JPTowerJoint
import Q484.SignedFull.SinglePaidTowerFixed33
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Q484.Height.MarkedProjection Q484.Main Filter
open scoped Classical

private noncomputable abbrev jointMaskedEntry33 {G K : Type} (s : Finset G) (x : G) (a b : K) : K :=
  if x ∈ s then a else b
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
local instance jointPricedPhysEq33 : DecidableEq (PairIndex I) := inferInstance
open Q484.AddChange Q484.CrystalFull Q484.Height.ComplexFactor Q484.Height.SigmaPeriods Q484.HeightFull Q484.JointCrystal Q484.Height.MarkedUnit Q484.PositiveSection
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
open NumberField IsDedekindDomain Q484.Division
open scoped NumberField
open Q484.Signed Q484.QuantTheta Q484.NodeVary Q484.Stopping
open IsDedekindDomain
set_option Elab.async false in
def singlePaidTowerJointTarget33 [Fintype (PairIndex I)] {marks : I → Type} [∀ i,Fintype (marks i)] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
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
    {L₀ : Type} [Field L₀] [NumberField L₀] (marksX : ∀ i : I, upperMarks i → L₀) (b₀ a₀ : ℕ) (h₁ : b₀+8 ≤ a₀) (h₂ : a₀+4 ≤ u)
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
    (loss : target.elim 2 (fun t => max (E+3) t + 4) ≤ (u:ℝ)) : Prop :=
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
    ∀ (curve : WeierstrassCurve.Affine L₀) (φ : A.pointsOver F → (curve.baseChange F).Point)
      (orig : I → A.pointsOver F)
      (hu₀ : ∀ i, markedX (φ (orig i)) = algebraMap L₀ F (marksX i ⟨i,le_rfl⟩)),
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
      chosenTotalIndex (fun j => (gridAffineX curve (φ (orig j)))⁻¹) cut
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
    let hn₀ : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ (Ω s) (U s) (hτ s))).submatrix e e)ᵀ
    let h₀ := fun j : Fin (2*r) → Fin d => eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b w => (left b w).map (eval node)) ∧
    let k := 2*r
    let ω := (2 * Real.pi * Complex.I : ℂ)
    let coeff := fun j => σ (eval node (coefficients row col r f a F j))
    let w := fun j : Fin k → Fin d => coefficients row col r f a F (selectCol ∘ e ∘ j)
    ∀ {Places Letters : Type} (chartIndex : Letters → Option (MarkIndex I J)) (chartScale : ℕ) (fields : Places → Type)
    [∀ v, NormedField (fields v)] [∀ v, IsUltrametricDist (fields v)]
    [∀ v, NormedAlgebra ℚ_[p] (fields v)]
    (embed : ∀ v, F →+* fields v) (parameters : ∀ v, MarkParam I J → fields v)
    (primes : Places → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖embed v a‖ ≤ 1 → (primes v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (embed v)) (fw : complexBallApproximation F)
    (operators : Places → ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × (BoundedFrequency d m)) → Matrix ((JetIndex d (jetOrder m)) × Y) ((JetIndex d (jetOrder m)) × Y) (MvPolynomial Letters F))
    (array : ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × (BoundedFrequency d m)) → Matrix ((JetIndex d (jetOrder m)) × Y) ((JetIndex d (jetOrder m)) × Y) F) (sourceCorrection : Matrix ((JetIndex d (jetOrder m)) × Y) ((JetIndex d (jetOrder m)) × Y) F) (correction : Places → Matrix ((JetIndex d (jetOrder m)) × Y) ((JetIndex d (jetOrder m)) × Y) F)
    (bound precision : ℝ) (hH : 0 ≤ bound) (hP : 0 ≤ precision)
    (hr8 : 8 ≤ (smoothR m)) 
    (valid : Places → Y → Prop)
    (recv : ∀ v, ∃ exc : Finset Y, chart ⊆ exc ∧
      exc.card * ⌊(smoothR m)⌋₊^40 ≤ Fintype.card Y ∧ ∀ y ∉ exc, valid v y)
    (c₁ s₀ : ℕ) (hc₁ : 2+2*(c₁:ℝ)+4*(s₀:ℝ) ≤ (smoothR m))
    (hu₁ : ((1-sourceCorrection).rank : ℝ)*(smoothR m)^31 ≤ (Fintype.card ((JetIndex d (jetOrder m)) × Y) : ℝ)*(2*(c₁:ℝ)))
    (ht : ∀ v, ((1-correction v).rank : ℝ)*(smoothR m)^31 ≤ (Fintype.card ((JetIndex d (jetOrder m)) × Y) : ℝ)*(2*(s₀:ℝ)))
    (hsize : ∀ v z i j, ‖embed v ((array z * sourceCorrection) i j)‖ ≤ (2:ℝ)^bound),
    let finish := fun (receiver : Places) (exc : Finset Y) (lift : (Fin k × (Fin ⌈(Q484.Scales.X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) F) =>
      ∀
      (q₁ : ℕ) (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
      (hq : q₁ ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
      (forms : Set ((Fin k → SingleCol I (PairIndex I)) → ℤ))
      (scalar : Fin k → SingleCol I (PairIndex I))
      (paid : singlePaidMaskedAt30 row col (U s) (hτ s) k m q₁ pool hq hdiv forms scalar)
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ e.symm ∘ collapseCol ∘ idx) =
      rankArchShift idx rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ e.symm ∘ collapseCol ∘ idx))),
    ∀ (hD : Δ i ≤ ∏ l ∈ pool, l),
    ∀ (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin k → SingleCol I (PairIndex I)) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := (samplingSubgroup scalar pool hq hdiv B).map
        (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (m^k)).toAddMonoidHom
      ∀ (V : Submodule ℚ ((Fin k → Fin d) → ℚ)),
      Module.finrank ℚ V < Module.finrank ℚ (equationSpace ℚ forms) →
      ∀ {b : ℝ}, V ≠ ⊥ → ∀ {height : ℕ}, (2:ℝ)^height ≤ b →
    (∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice V),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ))) →
    (Metric.infDist (WithLp.toLp 2 ((ω^k) • (fun u : Fin k → Fin d =>
      tensorAction k (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ (Ω s) (U s) (hτ s)) coeff (selectCol ∘ e ∘ u))))
      (complexSpace V : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    Function.Injective χ → S.index = m ∧
    singlePaidMaskedConclusion30 (k:=k) (m:=m) (d:=d) S sh exc left node (correction receiver) lift w χ ζ σ.toRingHom (Δ i) E target power K Cside C b
    let evaluated := fun v z => (operators v z).map (fun f => eval (parameters v)
      (MvPolynomial.map (embed v) (chartSubstitution row col chartScale chartIndex f)))
    let exponent := ⌈bound / (Real.log p / Real.log 2)⌉₊
    let liftPower := 2 * exponent + ⌈40 * precision / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v z (i j : (JetIndex d (jetOrder m)) × Y), i.2 ∉ chart → valid v i.2 → ‖(array z).map (embed v) i j - evaluated v z i j‖ ≤ (2:ℝ)^(-40*precision)) →
    (∀ v z i j, ‖(evaluated v z * (correction v).map (embed v)) i j‖ ≤ (2:ℝ)^bound) →
    ∃ except : Places → Finset Y, (∀ v, chart ⊆ except v) ∧
      (∀ v, (except v).card * ⌊(smoothR m)⌋₊^40 ≤ Fintype.card Y) ∧
    let masked := fun v z => Matrix.of fun (i j : (JetIndex d (jetOrder m)) × Y) =>
      jointMaskedEntry33 (except v) i.2 (evaluated v z i j) ((array z).map (embed v) i j)
    let residual := fun v z => (array z * sourceCorrection).map (embed v) - masked v z + evaluated v z * (1 - (correction v).map (embed v))
    ∃ lift : Places → ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × (BoundedFrequency d m)) → Matrix ((JetIndex d (jetOrder m)) × Y) ((JetIndex d (jetOrder m)) × Y) F,
      (∀ v, finish v (except v) (fun l z => lift v (l,z))) ∧
      jointEnvelope (K := F) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (exponent:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card ((JetIndex d (jetOrder m)) × Y) : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^liftPower / (p:ℝ)^exponent)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (residual v z).rank ∧
        ((lift v z).rank : ℝ)*(smoothR m)^31 ≤
          ((Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card Y / ⌊(smoothR m)⌋₊^40) : ℕ) : ℝ)*(smoothR m)^31 +
          (Fintype.card ((JetIndex d (jetOrder m)) × Y) : ℝ)*(2*(c₁:ℝ)+2*(s₀:ℝ))) ∧
      (∀ v z i j, ‖residual v z i j - embed v (lift v z i j)‖ ≤ (2:ℝ)^(-40*precision)) ∧
      ∀ v z i j,
        let raw := operators v z * (correction v).map (MvPolynomial.C : F →+* MvPolynomial Letters F) + (lift v z).map MvPolynomial.C
        localPair ((2:ℝ)^bound) ((2:ℝ)^(-40*precision)) (embed v ((array z * sourceCorrection) i j))
          (eval (parameters v) (MvPolynomial.map (embed v) (chartSubstitution row col chartScale chartIndex (raw i j))))

private abbrev jointPaidCanonical (I : Type) [LinearOrder I] [Fintype I] : Fintype (PairIndex I) := inferInstance
set_option Elab.async false in
theorem singlePaidTowerJoint33 [pairInst : Fintype (PairIndex I)] {marks : I → Type} [∀ i,Fintype (marks i)] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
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
    {L₀ : Type} [Field L₀] [NumberField L₀] (marksX : ∀ i : I, upperMarks i → L₀) (b₀ a₀ : ℕ) (h₁ : b₀+8 ≤ a₀) (h₂ : a₀+4 ≤ u)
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
    singlePaidTowerJointTarget33 (marks:=marks) (E:=E) (target:=target) (K:=K)
      e idx row col f a u v n hn hd hr hu hv side cost E₀ W T hw hflow axis
      marksX b₀ a₀ h₁ h₂ scale hα hα' hc₀
      deg c k hnc hs g hg₂ data analytic p place eF BF h1 h2 h3 h4 h6 hdim loss := by
  have pair_eq : pairInst = jointPaidCanonical I := Subsingleton.elim _ _
  subst pairInst
  unfold singlePaidTowerJointTarget33
  intro U
  let src := singlePaidTowerFixed33 (marks:=marks) (E:=E) (target:=target) (K:=K)
    e idx row col f a u v n hn hd hr hu hv side cost E₀ W T hw hflow axis
    marksX b₀ a₀ h₁ h₂ scale hα hα' hc₀
    deg c k hnc hs g hg₂ data analytic p place eF BF h1 h2 h3 h4 h6 hdim loss
  let hτ : ∀ s : L₀ →ₐ[ℚ] ℂ, (U s).det ≠ 0 := src.choose
  let power := src.choose_spec.choose
  have models := src.choose_spec.choose_spec
  refine Exists.intro hτ ?_
  intro Ω
  refine Exists.intro power ?_
  filter_upwards [models] with i run
  intro m D nz ne N R Y hK F G₀ fld nf alg tower group σ₀ root β₀ curve φ orig hu₀ B₀ B β coord
  obtain ⟨proj₀,stage⟩ := run (G₀:=G₀) hK σ₀ root β₀ curve φ orig hu₀
  refine ⟨proj₀,?_⟩
  intro R₀ Q hQ basis base mark coords mult ok proj
  have step₀ := stage R₀ Q hQ basis base mark coords
  refine Exists.imp ?_ step₀
  intro ζ step₁
  refine Exists.imp ?_ step₁
  intro χ step₂
  refine Exists.imp ?_ step₂
  intro changeRoot step₃
  refine Exists.imp ?_ step₃
  intro chart step₄
  refine Exists.imp ?_ step₄
  intro arch step₅
  have hval := step₅.2.2.2.1
  refine And.imp_right ?_ step₅
  intro rest1
  refine And.imp_right ?_ rest1
  intro rest2
  refine And.imp_right ?_ rest2
  intro rest3
  refine And.imp_right ?_ rest3
  intro rest4
  refine And.imp_right ?_ rest4
  intro rest5
  refine And.imp_right ?_ rest5
  intro rest6
  refine And.imp_right ?_ rest6
  intro rest7
  refine And.imp_right ?_ rest7
  intro rest8
  refine And.imp_right ?_ rest8
  intro rest9
  refine And.imp_right ?_ rest9
  intro rest10
  refine And.imp_right ?_ rest10
  intro rest11
  refine And.imp_right ?_ rest11
  intro rest12
  refine And.imp_right ?_ rest12
  intro rest13
  refine And.imp_right ?_ rest13
  intro rest14
  refine And.imp_right ?_ rest14
  intro rest15
  refine Exists.imp ?_ rest15
  intro labels price
  intro g₂ diagMap point letter D₀ bits G deg₁ size₁ deg₂ size₂ ξ cut series q left
  obtain ⟨envelope,models₀⟩ := price letter D₀ bits G deg₁ size₁ deg₂ size₂
  refine ⟨@envelope,?_⟩
  intro σ s L hl hL x cop node act hn₀ M h₀
  obtain ⟨model, fixed⟩ := models₀ σ L hl hL x cop
  refine ⟨model,?_⟩
  intro level ω coeff w Places Letters chartIndex chartScale fields nfLocal ultra algebraLocal
    embed parameters primes compat dense fw operators array sourceCorrection correction
    bound precision hb hp hr8 valid recv c₁ s₀ hc₁ hu₁ ht hsize finish
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    exact (NeZero.ne (m^(2*r))) (by rw [hm0, zero_pow (by omega : 2*r ≠ 0)])
  have hRpos : 0 < smoothR m := by linarith only [hr8]
  have hJpos : 0 < jetOrder m :=
    Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hm) (pow_pos hRpos 40))
  letI : Nonempty (JetIndex d (jetOrder m)) :=
    ⟨⟨fun _ => 0, by simpa [Smooth.jetDegree] using hJpos⟩⟩
  refine Q484.HeightGrid.singleTowerSelectedReceiver33 row col chartScale chartIndex p fields
    embed parameters primes compat dense fw operators array sourceCorrection correction
    bound precision hb hp hr8 chart valid recv c₁ s₀ hu₁ ht hsize finish ?_
  intro receiver exc count lift ranks q₁ pool facts hq hdiv forms scalar paid rr cc ff hf sh hs
  exact fixed exc count q₁ pool hq hdiv forms scalar paid rr cc ff hf sh hs
    hr8 hc₁ (correction receiver) (ht receiver) lift ranks

#print axioms singlePaidTowerJoint33
end
end Q484.CompareFull.Split
