import Q484.SignedFull.SinglePaidModel22
import Q484.SignedFull.SingleSymbolicShift22
open Q484.Arch
open Q484.Mixed Q484.Smooth
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main Q484.Scales Filter
attribute [local instance] sectionAlgebra
open Q484.HeightFull
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
theorem singlePaidShift22 {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime]
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (W : WeierstrassCurve ℚ)
    (input : ∀ σ : ℚ →+* ℂ, ∃ P, SignedPointPeriod (W.map σ) P)
    (hw1 : IsIntegral ℤ W.a₁) (hw2 : IsIntegral ℤ W.a₂)
    (hw3 : IsIntegral ℤ W.a₃) (hw4 : IsIntegral ℤ W.a₄)
    (hw6 : IsIntegral ℤ W.a₆) (level : ℕ)
    {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L) (k : Fin Ext.degree)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ d₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ d₀))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i) :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    let N := (m r)^(2*level)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] 
      [Algebra L F] [DecidableEq F] (σ : F →ₐ[L] ℂ),
      let E := (W.baseChange F).toAffine
      ∀ (D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
      (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
      (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
      (aff : A.pointsOver F ≃+ D.Point)
      (compat : ∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]),
    ∀ {I Base : Type} [LinearOrder I] [Fintype I] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})],
    ∀ (W₁ T₁ : PowerSeries ℚ) (hw : LongWEquation W W₁)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField W W₁)),
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ W.b₂))
    let g := algebraMap ℚ F (W.c₄/12)
    ∀ {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (hN : ¬ p ∣ N) (index : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let lab := chosenTowerLabel Ext e β
    let coords := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
    let e := index
    let root := fun a => ((roots a).val.toMul : F)
    ∀ (n : ℕ),
    ∀ (c t : I → F)
    [Nonempty (MarkParam I (PairIndex I))] {axes : PsiAxis I → Type} (axis : Sigma axes ≃ (PairIndex I))
    {A : Type} [Fintype A] (pol : A → MvPolynomial (Unit × P axes) F)
    (D J₀ bits : ℕ)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (G : ℝ) (hG : 0 ≤ G) (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : G+bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    ∀ (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F),
    ∀ {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I (PairIndex I)),
    let π := single.symm ∘ collapseCol ∘ e
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let base := fun z : Fin d → ZMod N => chosenGeneratorPoint e lab coords root (Multiplicative.ofAdd z)
    let raw := fun z => rawPsiPoint (base z) c row col (values z) (tor z)
    let pt := fun y : Fin d₁ → ZMod N => if ok (y ∘ π) then raw (y ∘ π) else 0
    let jetFields := rank61SingleFields π (rawPsiField n g t row col e)
    let f := fun (u : A) (y : Fin d₁ → ZMod N) (k : Fin d₁ → ℕ) => letterCoeff (pol u)
      (fun j => algebraicJet (fun i => hjetField jetFields i) (eval (pt y)) ((psiChartVar axis j).elim 1 X)) k
    ∀ (b : ℕ) (price : ℝ) (fw : complexBallApproximation F) (hr : 0 ≤ smoothR (m r)),
    jetRowCosts p place J₀ (fun u y k (_ : Unit) => f u y k)
      (smoothR (m r)) b price price price →
    let entries := fun u => productJet J₀ (fun y k => if ok (y ∘ π) then f u y k else 0)
    ∃ U : Matrix (JetIndex d₁ J₀ × (Fin d₁ → ZMod N)) (JetIndex d₁ J₀ × (Fin d₁ → ZMod N)) F,
      ((1 - U).rank : ℝ) * smoothR (m r)^31 ≤
        (Fintype.card (JetIndex d₁ J₀ × (Fin d₁ → ZMod N)) : ℝ) * (2 * (b:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (entries i * U) j k = z) price ∧
      (∀ v i j k, ‖algebraMap F (receiveField F p place v) ((entries i * U) j k)‖ ≤ (2:ℝ)^price) ∧
      (∀ (ψ : F →+* ℂ) i j k, ‖ψ ((entries i * U) j k)‖ ≤ (2:ℝ)^price) ∧
    ∀ (v : ↥(primesOverFinset place (𝓞 F))),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (τ : receiveField F p place v →+* K)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖),
    let σ := τ.comp (algebraMap F (receiveField F p place v))
    ∀ (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (depth : ℕ) (hdepth : 39 ≤ depth)
    (hleft : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hsmall : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
    (hzright : ∀ i, ‖z (.inr i)‖ ≤ 1) (keep : (Fin d → ZMod N) → Prop),
    σ (algebraMap L F g₂) = ((W.baseChange F).map σ).c₄/12 →
    (PowerSeries.map σ series = scalarSeries (longX (PowerSeries.map (algebraMap ℚ K) W₁)⁻¹
        (PowerSeries.map (algebraMap ℚ K) T₁) ((W.baseChange F).map σ).b₂) →
      chosenTowerLocal p e lab coords roots σ n z (algebraMap L F g₂) series c t keep values tor) →
    ∃ (shift : Equiv.Perm (Fin d₁ → ZMod N)) (rr : I → ZMod N × ZMod N)
      (cc : PairIndex I → ZMod N) (ff : (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      (∀ a b, ff (a+b) = ff a + ff b) ∧
      (∀ y, Multiplicative.ofAdd (shift y ∘ π) =
        rankArchShift e rr cc (fun _ a _ => ff a) (Multiplicative.ofAdd (y ∘ π))) ∧
    (∀ idx : A, ∀ node : MarkParam I (PairIndex I) → F,
    let T := psiChartSeries g n row col series axis (pol idx)
    let q := chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c ⌈41*P₀⌉₊
    let label : (Fin d₁ → ZMod N) ≃ Multiplicative (Fin d₁ → ZMod N) :=
      ⟨fun y => Multiplicative.ofAdd (shift y), fun t => shift.symm t.toAdd,
        fun y => shift.symm_apply_apply y, fun t => by simp⟩
    let E := Equiv.prodCongr (Equiv.refl (JetIndex d₁ J₀)) label
    let raw := fun t : Multiplicative (Fin d₁ → ZMod N) =>
      rank61SingleSymbolic e single row col (chosenGeneratorField (n:F) g) (base (t.toAdd ∘ π)) q
    let paid := fun y : Fin d₁ → ZMod N =>
      rank61SingleSymbolic e single row col (chosenGeneratorField (n:F) g) (base (shift y ∘ π)) q
    let left := productJet J₀ raw
    left.submatrix E E = productJet J₀ paid ∧
    (left.map (eval node)).submatrix E E = (productJet J₀ paid).map (eval node) ∧
    ((left.map (MvPolynomial.map σ)).map (eval z)).submatrix E E =
      ((productJet J₀ paid).map (MvPolynomial.map σ)).map (eval z)) ∧
    ∀ idx y, keep (y ∘ π) → ok (y ∘ π) →
    let T := psiChartSeries g n row col series axis (pol idx)
    let q := chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c ⌈41*P₀⌉₊
    let singleGen := fun j => algebraicJet (fun i => hjetField jetFields i) (eval (pt y))
      ((psiChartVar axis j).elim 1 X)
    ∀ k, (∑ i, k i) ≤ J₀ →
      ‖σ (letterCoeff (pol idx) singleGen k) - eval z (MvPolynomial.map σ
        (rank61SingleSymbolic e single row col (chosenGeneratorField (n:F) g)
          (base (shift y ∘ π)) q k))‖ ≤ (2:ℝ)^(-40*P₀) ∧
      ‖σ (letterCoeff (pol idx) singleGen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [singlePaidModel22 scale a hα p W input hw1 hw2 hw3 hw4 hw6 level
    Ext e s c k he a₀ d₀ image g₂ data deg hc hs] with r run
  intro recv P₀ N nz F _ _ _ _ σ E D _ _ h1 h2 h3 h4 h6 aff compat I Base _ _ _ _ _ place _ _
    W₁ T₁ hw hflow series g d _ _ hN index β roots lab coords idx root n c₁ t _ axes axis A₁ _ pol
    D₁ J₀ bits φ₀ ii hii G hG hdeg hdy hD hj hprice ok values tor d₁ single π row col base raw pt
    fields f b price fw hr costs entries
  obtain ⟨U,rank,env,finite,arch,localRun⟩ := run σ D h1 h2 h3 h4 h6 aff compat (I:=I) place
    W₁ T₁ hw hflow hN index β roots n c₁ t axis pol D₁ J₀ bits φ₀ ii hii G hG hdeg hdy hD hj hprice
    ok values tor single b price fw hr costs
  refine ⟨U,rank,env,finite,arch,?_⟩
  intro v K _ _ _ _ _ τ hτ ρ z₀ z hc₁ depth hdepth hleft hsmall hzright keep hg₂ build
  obtain ⟨shift,rr,cc,ff,hff,hshift,err⟩ :=
    localRun v τ hτ z₀ hc₁ depth hdepth hleft hsmall hzright keep hg₂ build
  refine ⟨shift,rr,cc,ff,hff,hshift,?_,err⟩
  intro j node T q
  exact singleSymbolicShift22 idx single row col (chosenGeneratorField (n:F) g)
    base q shift J₀ node ρ z

#print axioms singlePaidShift22
end Q484.Signed.Direct

