import Q484.MixedFull.JetRowMono
import Q484.QuantFull.GeometricPhysicalCosts
import Q484.QuantFull.TowerArithmetic
import Q484.QuantFull.EventualTowerScaleBound
import Q484.QuantFull.FixedTowerZ
import Q484.ChartPhysical.MarkedTorusCosts
import Q484.OneEquation.LayerBall
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000
theorem eventualTrueRow {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hp : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (R₀ : E.points × Additive (T → Kˣ))
    (d ef w c : ℕ) (hw : 1 ≤ w) {seq aux : ℕ → ℕ} (hs : PaperScale seq aux) :
    ∀ᶠ j in atTop, let m := seq j
    ∀ {N : ℕ} [NeZero N]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (k cost b₀ : ℕ) (hcost : towerLargeExponent d w+130 ≤ cost)
    (hb₀ : towerLargeExponent d w+131 ≤ b₀)
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F) (Q : vectorPoints E T F),
    N • Q = vectorMarked E T R₀ →
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    towerArithmetic C bix ιe (fun i => ⇑(D₁ i)) p v₀ m d c w label Q →
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let R := smoothR m
    let H := (m:ℝ)*R^(d+3)
    ∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (poly w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((poly w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((poly w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C (fun i => ⇑(D₁ i)) ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      jetRowCosts p v₀ (jetOrder m) (fun u y j (_ : Unit) => rows u y j)
        R c ((m:ℝ)*R^cost*Real.log 2)
        (min (precision (exponent l (k+1)) m (aux j) * R^(b₀-1)) ((m:ℝ)*R^cost))
        ((m:ℝ)*R^cost) := by
  let h := mixedDirectionIndex bix ιe
  obtain ⟨bz,G,hG,hz⟩ := fixedTowerZ (mixedOtherW bix h P)
  obtain ⟨Htor,hHtor,hmarked⟩ := markedTorusCosts (E := E) R₀
  have ht := smooth_top.comp hs.m_top
  filter_upwards [eventualTowerScaleBound hs ρ T dim l bz d w c hG hHtor, layerBallCost hs ef,
    ht.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop Htor),
    hs.D_top.eventually (eventually_ge_atTop 1)] with j scale ball hr₁ htor hD
  intro m N nz p hp₀ v₀ hm₀ hv k cost b₀ hcost hb₀ F fld nf alg label Q hQ hdis data σ R H
  intro ft bits poly hbits hd hjoint hcplx hfinite rows
  obtain ⟨pureLabel,ok,arch,recvHeight,sample,B₀,B,G₁,H₁,hl,hs₀,hcard,hpos',hrx,hB₀,hB₀',hB',
    hG₁₀,hG₁',hx₁,hB,ha,hH,hN,hb,hG₁,hbad,hbad',hrecv⟩ := data
  obtain ⟨f₀,a₀,hf₀,ha₀,hfee,hmax,hfin,harch⟩ := hmarked F
  obtain ⟨he,hw₁,hwA⟩ := hz F
  have hball := ball F hdis w (Nat.cast_nonneg _)
  rw [Real.rpow_natCast] at hball
  have ha₀' : ∀ v, a₀ v ≤ R^w := fun v =>
    (hmax v).trans (le_trans htor (le_self_pow₀ hr₁ (Nat.ne_of_gt hw)))
  let r := towerLargeExponent d w + 130
  have hprec : (m:ℝ) ≤ precision (exponent l (k+1)) m (aux j) := by
    unfold precision
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    exact Real.one_le_rpow (by exact_mod_cast hD) (by unfold exponent; positivity)
  have hr : r ≤ b₀-1 := by unfold r; omega
  have hdub : (m:ℝ)*R^r ≤ precision (exponent l (k+1)) m (aux j) * R^(b₀-1) :=
    mul_le_mul hprec (pow_le_pow_right₀ hr₁ hr) (pow_nonneg (zero_le_one.trans hr₁) _)
      ((Nat.cast_nonneg _).trans hprec)
  refine jetRowCosts.raiseExponent (u := r) (recv := (m:ℝ)*R^r) ?_ hr₁ hcost
    (le_min hdub (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ hcost) (Nat.cast_nonneg _)))
  rw [← Real.rpow_natCast]
  have hrecv' := hrecv bits poly hbits hd hjoint hcplx hfinite
  refine scaledTowerCosts bix ιe label p v₀ C Q pureLabel hl id poly ok arch R₀ hQ
    (sourceTorusFreq ιe) (fun freq => gridWeight ιe (sourceTorusFreq ιe freq))
    ?_ ?_ f₀ a₀ hf₀ ha₀ hfee c d w bz G (r:ℝ) recvHeight sample hs₀ hcard hpos' (scale r le_rfl) hball hrx ha₀'
    hfin harch D₁ P hp B₀ B G₁ H₁ hB₀ hB₀' hB' hG₁₀ hG₁' hd he hjoint hw₁ hx₁ hcplx hwA hG hB
    ha hH hN hb hG₁ ?_ ?_ hrecv'
  · exact fun freq => towerFrequencySize ιe freq |>.1
  · exact fun freq => towerFrequencySize ιe freq |>.2
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad v z)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad' v z)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy

#print axioms eventualTrueRow
end Q484.QuantTheta


