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
theorem psiSignedWindowWideDyadicReference {seq Δ : ℕ → ℕ} {I K : Type} [Fintype I]
    (E : I → WeierstrassCurve ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂) (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄) (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) {J₀ : I ⊕ (Bool × Fin 2) → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] (B : Bool × Fin 2 → WeierstrassCurve K) {d : ℕ}
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (Λ η : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ)
    (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) (hpPoleMarks (E₀ i) i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (hpPoleMarks (E₀ i) i))
    (sigma : ∀ i, SigmaPeriods (E₀ i).S (Λ i) (η i))
    (columns : ∀ i (r : Fin 2) (j : Fin d),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η i (if r = 0 then (1,0) else (0,1)) else 0))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {G : I ⊕ (Bool × Fin 2) → Type*} [∀ i, AddCommGroup (G i)] (π : ∀ i, ℂ →+ G i)
    (period : ∀ i k, π i (FW.period (periods i) k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)))
    (add : ∀ i j z, (E₀ i).S z ≠ 0 → ((E₀ i).X z - (E₀ i).X ((E₀ i).q i j)) *
      ((E₀ i).S z * (E₀ i).S ((E₀ i).q i j))^2 =
      -((E₀ i).S (z + (E₀ i).q i j) * (E₀ i).S (z - (E₀ i).q i j)))
    (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∃ W₀ T₀ : I → PowerSeries ℚ, (∀ i, LongWEquation (E i) (W₀ i)) ∧
    (∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))) ∧
    ∀ᶠ i in atTop,
    let m := seq i
    let pack := precision α m (Δ i)
    ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → (∀ i, τ (algebraMap K F (Sum.elim (fun j => algebraMap ℚ K ((E j).c₄/12)) (fun j => (B j).c₄/12) i)) = (E₀ i).g₂) →
    (∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW (Sum.elim (fun i => algebraMap ℚ K ((E i).c₄/12)) (fun i => (B i).c₄/12)) Y (signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 ≤ Cdel →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks (E₀ i) i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
    PsiWindowWideDyadicOutput (fun i => scalarSeries (longX (W₀ i)⁻¹ (T₀ i) (E i).b₂)) (fun i => (E i).c₄/12) n₀ b ⌈C₁*pack⌉₊ pack τ ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨W₀,T₀,hw,hfl,prices⟩ := psiWindowWideDyadicOutput E h1 h2 h3 h4 h6 n₀ scale hα hc b J₀
  refine ⟨W₀,T₀,hw,hfl,?_⟩
  filter_upwards [prices, scale.m_top.eventually
    (hpSignedManyWideDyadicMarked E₀ e P₀ s M₁ hM₁ hP htor Λ η periods fw hadd sigma columns period_eq zeros π period free add
      (Sum.elim (fun i => algebraMap ℚ K ((E i).c₄/12)) (fun i => (B i).c₄/12)) Y imag k p v b c T hk hp hv hb ht),
    scale.precision_square α ((b+7+v+50:ℕ):ℝ), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (1+2*((c+2:ℕ):ℝ)))]
    with i price model hs hd hR
  dsimp only
  intro inst F f alg τ ζ hζ hi h₂ hY ok values Cdel C₀ hC₀ hc' hval hgeo
  let m := seq i
  let pack := precision α m (Δ i)
  let R := smoothR m
  let w := b+7
  have hzero : 0 ≤ R := le_trans (by positivity : (0:ℝ) ≤ 1+2*((c+2:ℕ):ℝ)) hR
  have hreserve : 1+2*((c+2:ℕ):ℝ) ≤ Cdel*R := hR.trans (le_mul_of_one_le_left hzero hc')
  have hsize : pack*R^(w+v+50) ≤ (m:ℝ)^2 := by simpa only [Real.rpow_natCast] using hs
  have hP' : (m:ℝ) ≤ pack := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (show 0 ≤ 2*α by positivity))
  refine price τ ζ imag _ _ _ c T Cdel pack C₀ hi
    (model F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hP' hsize hC₀ hreserve hval hgeo)

#print axioms psiSignedWindowWideDyadicReference
end Q484.Height
