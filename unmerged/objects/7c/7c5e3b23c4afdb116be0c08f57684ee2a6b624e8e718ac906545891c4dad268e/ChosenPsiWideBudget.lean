import Q484.HeightFull.ChosenPsiWideModel
import Q484.SingleCrystal.ChainSignedWideDyadicModel
import Q484.HeightComplex.DyadicFamily
import Q484.HeightComplex.DyadicGeometry
import Q484.SingleCrystal.ChainWideDyadicModel
import Q484.SingleCrystal.ChainSignedWideDyadicFrame
import Q484.SingleCrystal.ChainWideDirectionBudget
import Q484.HeightComplex.PrincipalModeData

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal


open Q484.HeightDisk Q484.Signed.Direct
theorem psiSignedWideDyadicBudget {seq Δ : ℕ → ℕ} (E : WeierstrassCurve ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) {I K : Type} [Fintype I] {J₀ : PsiAxis I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : FW.Periods) (S : PsiAxis I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable periods (S i)) (hadd : ∀ i, FW.Addition periods E₀ i (S i))
    (data : FW.ModeData E₀ e P₀ periods S)
    (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 1 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∃ W₀ T₀ : PowerSeries ℚ, LongWEquation E W₀ ∧
    PowerSeries.derivative (PowerSeries.X*T₀) = PowerSeries.subst (PowerSeries.X*T₀) (longField E W₀) ∧
    ∀ᶠ i in atTop, let m := seq i
    let pack := precision α m (Δ i)
    ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F (algebraMap ℚ K (E.c₄/12))) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    ,
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameW (algebraMap ℚ K (E.c₄/12)) Y (signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    ∀ (Cdel C₀ : ℝ), 1 ≤ Cdel → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    DyadicGeometry (m := m) (k := k) Z E₀ periods S ok p v ((R^v)⁻¹) →
    PsiWideDyadicOutput (scalarSeries (longX W₀⁻¹ T₀ E.b₂)) (E.c₄/12) n₀ b ⌈C₁*pack⌉₊ pack τ ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨W₀,T₀,hw,hfl,prices⟩ := psiSignedWideDyadicModel E h1 h2 h3 h4 h6 n₀ scale hα hc
    E₀ e P₀ s M₁ hM₁ hP htor periods S fw hadd data Y imag k p v b c T hk hp hv hb ht
  refine ⟨W₀,T₀,hw,hfl,?_⟩
  filter_upwards [prices,(smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop (1+2*((c+2:ℕ):ℝ)))] with i prices hR
  intro m pack inst F f alg τ ζ hζ hi h₂ hY ok values w R Z M W point Cdel C₀ hc' hc₀ hval hgeo
  have hzero : 0 ≤ R := le_trans (by positivity : (0:ℝ) ≤ 1+2*((c+2:ℕ):ℝ)) hR
  exact prices F τ ζ hζ hi h₂ hY ok values Cdel C₀ hc₀
    (hR.trans (le_mul_of_one_le_left hzero hc')) hval hgeo

#print axioms psiSignedWideDyadicBudget
end Q484.Height
