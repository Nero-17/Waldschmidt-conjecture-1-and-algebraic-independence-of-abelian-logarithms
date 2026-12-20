import Q484.Crystal.ExceptionNeroFixedUniqueRecv
import Q484.MixedSlots.ThreeGridDScaleBudgetN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2100000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
open MvPolynomial
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
open Q484.MixedSlots Q484.Main Q484.NodeVary
open scoped PeriodPair
def fixedUniqueRecvBudgetGoal {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (scale : PaperScale M D)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})]
    (hΩ : IsUnit Ω₀.det) (pp : Label I J → PeriodPair)
    (h : (Fin (k₀+1) → Fin d) → ℂ)
    (c₁ : ℝ) (ef : ℕ) (u T A C : ℝ) (bMin : ℕ) (a₁ : ℝ → ℕ)
    (costExp gridExp : ℝ → ℝ) : Prop :=
    let δ := 2 * Real.pi * Complex.I
    let k := k₀+1
    let origin := firstA w first (fun l => (A₀ l).map (algebraMap F L)) e weight
    let matrix := receivePolynomial e (receiveShears L)
    let tangent := receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)
    let gen := threeGridManyVectorN6 pp (fun i => threeGridDReadN7 e δ tangent i 0)
      (fun i => threeGridDReadN7 e δ tangent i 1)
    let valid := fun (t : ℝ) (r : ℕ) (S : AddSubgroup ((Fin k → Fin d) → ZMod (M r^k))) =>
      S.index = M r ∧
      (∀ [NeZero (M r^k)] [Fintype S], sampledBounds h (M r) k (M r^k) S) ∧
      GridTest k matrix (algebraMap L ℂ) tangent tensor (M r) (D r) 3 t S
    (∀ t : ℝ, ∃ᶠ r in atTop, ¬ 3 ∣ M r ∧ ∃ S, valid t r S) →
    (∀ (b : ℕ), bMin ≤ b → 43 ≤ (b:ℝ) →
      ∀ u₂ T₂ z₂ : ℝ, u ≤ u₂ → T ≤ T₂ → 45 ≤ u₂ → 49 ≤ T₂ →
      u₂+3 ≤ z₂ → 10*c₁ ≤ z₂ → (b:ℝ)+5 ≤ z₂ →
      ∀ accuracy : ℝ, 0 < accuracy →
      ∀ E₀ C₀ cGrid : ℝ, 2*(2*(z₂+1)+1) ≤ E₀ → 0 ≤ C₀ →
      costExp accuracy ≤ C₀ → gridExp accuracy ≤ cGrid → (b:ℝ)+2 ≤ cGrid →
      ∀ t : ℝ, ∀ᶠ r in atTop, ¬ 3 ∣ M r → ∀ S, valid t r S →
      let x := smoothR (M r)
      let N := M r ^ k
      let η := (x ^ b)⁻¹
      let ρ := (x ^ ((b : ℝ)+1))⁻¹
      let W := (2:ℝ)^⌈x^2⌉₊
      let K₂ := (2:ℝ)^30 * ((2*d+2 : ℕ):ℝ) + (2:ℝ)^30 * (a₁ accuracy : ℝ)
      0 < N → 0 < η → η ≤ 1 → 0 < ρ →
      ∀ (bad : Finset (Fin d → Fin N)) (region : Set (Fin d → ℝ)),
        bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → Fin N) →
        (∀ a ∉ bad, 3 * η ≤ Metric.infDist (gridPoint a) regionᶜ) →
        (∀ y ∈ region, ∀ i, η ≤ y i ∧ y i ≤ 1 - η) →
        generatorBalls gen region η ρ W →
        ThreeGridDConsumerN7 L w first e A₀ weight (fun _ => Ω₀) M D ef E₀ K₂ C₀ accuracy tensor b cGrid u₂ T₂ A C r S ι Γ v₀ →
        ¬ NodeGrid L M D k d 3 ef E₀ K₂ C₀ accuracy (Label I J × Fin 5) origin tensor b cGrid k u₂ T₂ A C r matrix tangent S ι Γ v₀) →
    ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
      ∀ t : ℝ, ∃ᶠ r in atTop, ¬ 3 ∣ M r ∧ ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod (M r^k)),
        S.index = M r ∧
        (∀ [NeZero (M r^k)] [Fintype S], sampledBounds h (M r) k (M r^k) S) ∧
        GridTest k matrix (algebraMap L ℂ) tangent tensor (M r) (D r) 3 t S ∧
        ¬ NodeGrid L M D k d 3 ef₂ E₀ K₂ C₀ accuracy (Label I J × Fin 5) origin tensor b₀ cGrid k u₂ T₂ A₂ C₃ r matrix tangent S ι Γ v₀

theorem fixedUniqueRecvBudget {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (scale : PaperScale M D)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})]
    (hΩ : IsUnit Ω₀.det) (pp : Label I J → PeriodPair)
    (h : (Fin (k₀+1) → Fin d) → ℂ)
    (c₁ : ℝ) (ef : ℕ) (u T A C : ℝ) (bMin : ℕ) (a₁ : ℝ → ℕ)
    (costExp gridExp : ℝ → ℝ) :
    fixedUniqueRecvBudgetGoal L w first e A₀ weight Ω₀ M D scale tensor ι Γ v₀ hΩ pp h c₁ ef u T A C bMin a₁ costExp gridExp := by
  unfold fixedUniqueRecvBudgetGoal
  intro δ k origin matrix tangent gen valid freq run
  obtain ⟨ef₂,η,u₂,T₂,A₂,C₃,z₂,hη,hu,hT,hz,hz',hef,hu',hT',hA,hC₃,b,hmin,acc⟩ :=
    threeGridDScaleBudgetN7 e Ω₀ hΩ pp scale (Nat.succ_pos k₀) c₁ ef u T A C bMin a₁ costExp gridExp
  subst ef₂ A₂ C₃
  refine ⟨ef,η,u₂,T₂,A,C,z₂,hη,hu,hT,hz,hz',?_⟩
  intro accuracy ha
  obtain ⟨E₀,K₂,C₀,b₀,cGrid,hE,hC,hb,hbz,hbg,hbb,hcost,hgrid,hK,balls⟩ := acc accuracy ha
  subst b₀ K₂
  refine ⟨E₀,((2:ℝ)^30 * ((2*d+2 : ℕ):ℝ) + (2:ℝ)^30 * (a₁ accuracy : ℝ)),C₀,b,cGrid,hE,hC,hb,hbz,hbg,?_⟩
  intro t
  refine fixedUniqueRecv L w first e A₀ weight (fun _ => Ω₀) M D ef E₀
    ((2:ℝ)^30 * ((2*d+2 : ℕ):ℝ) + (2:ℝ)^30 * (a₁ accuracy : ℝ))
    C₀ accuracy tensor b cGrid u₂ T₂ A C ι Γ v₀ (fun _ => hΩ) h t (freq t) ?_
  refine Filter.Eventually.mono (Filter.Eventually.and balls (run b hmin hb u₂ T₂ z₂ hu' hT' hu hT hz hz' hbz accuracy ha E₀ C₀ cGrid hE hC hcost hgrid hbg t)) ?_
  rintro r ⟨hr,step⟩
  intro hp S hs
  obtain ⟨hn,he,he',hrho,bad,region,card,dist,edge,good⟩ := hr
  exact step hp S hs hn he he' hrho bad region card dist edge good

#print axioms fixedUniqueRecvBudget
end Q484.Crystal.NeroFirstCopy



