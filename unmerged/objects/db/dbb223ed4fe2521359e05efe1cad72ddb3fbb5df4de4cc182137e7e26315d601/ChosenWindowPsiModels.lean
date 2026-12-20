import Q484.HeightFull.ChosenWindowPsiNodes
import Q484.HeightFull.ChosenWindowPsiGTwo
import Q484.HeightFull.ChosenWindowPsiTower
import Q484.SingleCrystal.ChainSignedManyWideNodes
import Q484.SingleCrystal.ChainWindowTowerChart
import Q484.HeightFull.ChosenWindowPsiWideReference
import Q484.SingleCrystal.ChainSignedManyWideDyadicMarked
import Q484.HeightFull.ChosenWindowPsiWideActual
import Q484.SingleCrystal.ChainSignedManyWideDyadicMarked
import Q484.SingleCrystal.ChainManyDyadicFamily
import Q484.SingleCrystal.ChainManyDyadicGeometry
import Q484.SingleCrystal.ChainWideDyadicModel
import Q484.SingleCrystal.ChainSignedManyWideDyadicFrame
import Q484.SingleCrystal.ChainWideDirectionBudget
import Q484.SingleCrystal.ChainManyModeData

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal


open Q484.HeightDisk Q484.Signed.Direct
attribute [local instance] modeLabelsFintype
open Q484.Crystal
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 40000
variable {I K : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field K] [NumberField K] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) {G : Type*} [AddCommGroup G] (D : WindowTowerChart G I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "P₀" => (manyNodeSplitPeriods f D.Ω₀ D.Ω₁ βbase γ₀)
local notation "M₁" => (manyNodeSplitBasis f D.Ω₀ D.Ω₁ βbase γ₀ (manyNodeFrameCross (fun i j => (D.chart i).ζ ((D.chart i).q i j)) (fun i j => (D.chart i).q i j)))
theorem psiTowerWideModels {seq Δ : ℕ → ℕ}
    (E : I → WeierstrassCurve ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂) (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄) (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁)
    (B : Bool × Fin 2 → WeierstrassCurve K)
    (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∃ W₀ T₀ : I → PowerSeries ℚ, (∀ i, LongWEquation (E i) (W₀ i)) ∧
    (∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))) ∧
    ∀ᶠ i in atTop,
    let m := seq i
    let pack := precision α m (Δ i)
    ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    [Algebra F ℂ] (ζ : F), algebraMap F ℂ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    algebraMap F ℂ (algebraMap K F imag) = Complex.I →
    let g₂ := Sum.elim (fun j => algebraMap ℚ K ((E j).c₄/12)) (fun j => (B j).c₄/12)
    let g₃ := Sum.elim (fun j => algebraMap ℚ K ((E j).c₆/216)) (fun j => (B j).c₆/216)
    (∀ i, WindowChart (D.chart i) (D.periods i) (D.Λ i) (D.η i) i (markedShort (g₂ i) (g₃ i)) F) →
    (∀ i j, (algebraMap F ℂ) (algebraMap K F (Y i j)) = (D.chart i).Y ((D.chart i).q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) (Labels (upperMarks (I := I))))
    (Cdel C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW (Sum.elim (fun i => algebraMap ℚ K ((E i).c₄/12)) (fun i => (B i).c₄/12)) Y (signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 ≤ Cdel →
    (∀ x, ok x → GridManyValues (algebraMap F ℂ) (values x) Z D.chart
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks (D.chart i) i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period (D.periods i) t) → ok x) →
    PsiWindowWideDyadicOutput (fun i => scalarSeries (longX (W₀ i)⁻¹ (T₀ i) (E i).b₂)) (fun i => (E i).c₄/12) n₀ b ⌈C₁*pack⌉₊ pack (algebraMap F ℂ) ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨W₀,T₀,hw,ht,work⟩ := psiTowerWideNodes f D βbase γ₀ E h1 h2 h3 h4 h6 n₀ scale hα hc
    B Y imag k p v b c T hk hp hv hb ht
  refine ⟨W₀,T₀,hw,ht,?_⟩
  filter_upwards [work] with i price
  dsimp only
  intro inst F fF alg ac ζ hζ hi models
  exact price F (algebraMap F ℂ) ζ hζ hi (fun i => (models i).psiG₂)
#print axioms psiTowerWideModels
end Q484.Height
