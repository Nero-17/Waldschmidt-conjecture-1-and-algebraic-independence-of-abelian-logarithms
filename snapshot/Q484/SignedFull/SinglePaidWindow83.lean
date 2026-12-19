import Q484.SignedFull.SingleTowerWindow83
import Q484.HeightFull.Rank61SingleMaskRows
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
theorem singlePaidWindow83 {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})],
    ∀ (E₀ : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E₀.a₁) (h2 : IsIntegral ℤ E₀.a₂) (h3 : IsIntegral ℤ E₀.a₃)
    (h4 : IsIntegral ℤ E₀.a₄) (h6 : IsIntegral ℤ E₀.a₆) (hw : LongWEquation E₀ W₁)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField E₀ W₁)),
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ E₀.b₂))
    let g := algebraMap ℚ F (E₀.c₄/12)
    ∀ {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N) {B : Type} [AddCommGroup B]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coords : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let root := fun a => ((roots a).val.toMul : F)
    ∀ (hcoord : ∀ P : B, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coords P r)) (n : ℕ),
    ∀ (c t : I → F)
    [Nonempty (MarkParam I (PairIndex I))] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    {A : Type} [Fintype A] (pol : A → MvPolynomial (Unit × P L) F)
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
    let W := rank61SingleFields π (rawPsiField n g t row col e)
    let f := fun (u : A) (y : Fin d₁ → ZMod N) (k : Fin d₁ → ℕ) => letterCoeff (pol u)
      (fun j => algebraicJet (fun i => hjetField W i) (eval (pt y)) ((psiChartVar axis j).elim 1 X)) k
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
    chosenTowerLocal p e lab coords roots σ n z g series c t keep values tor →
    ∃ (shift : Equiv.Perm (Fin d₁ → ZMod N)) (rr : I → ZMod N × ZMod N)
      (cc : PairIndex I → ZMod N) (ff : (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      (∀ a b, ff (a+b) = ff a + ff b) ∧
      (∀ y, Multiplicative.ofAdd (shift y ∘ π) =
        rankArchShift e rr cc (fun _ a _ => ff a) (Multiplicative.ofAdd (y ∘ π))) ∧
    ∀ idx y, keep (y ∘ π) → ok (y ∘ π) →
    let T := psiChartSeries g n row col series axis (pol idx)
    let q := chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c ⌈41*P₀⌉₊
    let singleGen := fun j => algebraicJet (fun i => hjetField W i) (eval (pt y))
      ((psiChartVar axis j).elim 1 X)
    ∀ k, (∑ i, k i) ≤ J₀ →
      ‖σ (letterCoeff (pol idx) singleGen k) - eval z (MvPolynomial.map σ
        (rank61SingleSymbolic e single row col (chosenGeneratorField (n:F) g)
          (base (shift y ∘ π)) q k))‖ ≤ (2:ℝ)^(-40*P₀) ∧
      ‖σ (letterCoeff (pol idx) singleGen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [singleTowerWindow83 scale a hα p] with r run
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ E₀ W₁ T₁ h1 h2 h3 h4 h6 hw hflow series g
    d _ _ N _ hN B _ e lab coords roots root hcoord n c t _ L axis A _ pol D J₀ bits φ₀ ii hii G hG hdeg hdy hD hj hprice
    ok values tor d₁ single π row col base raw pt W f b price fw hr data entries
  obtain ⟨U,rank,env,finite,arch⟩ := physicalMaskedJetCosts (fun y => ok (y ∘ π)) fw hr f data
  refine ⟨U,rank,env,finite,arch,?_⟩
  intro v K _ _ _ _ _ τ hτ σ z₀ z hc depth hdepth hleft hsmall hzright keep geom
  have hroot : ∀ t, root t ^ N = 1 := by
    intro t
    exact congrArg (fun u : Fˣ => (u : F)) (show (roots t).val.toMul ^ N = 1 from (roots t).property)
  exact run (I:=I) place v τ hτ E₀ W₁ T₁ h1 h2 h3 h4 h6 hw hflow hN e lab coords roots hroot hcoord n z₀ c t axis
    hc depth hdepth hleft hsmall pol D J₀ bits hzright φ₀ ii hii G hG hdeg hdy hD hj hprice keep ok values tor geom single
#print axioms singlePaidWindow83
end Q484.Signed.Direct
