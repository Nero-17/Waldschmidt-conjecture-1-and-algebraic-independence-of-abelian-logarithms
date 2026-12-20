import Q484.HeightFull.RankArchGeneratedCoordBase
import Q484.HeightFull.RankArchGeneratedTheta
import Q484.SignedFull.DirectPsiSigmaMap
import Q484.HeightFull.CommonFrame
import Q484.HeightFull.RankArchGeneratedScaleCoord
import Q484.HeightFull.RankArchLongBaseMap
import Q484.HeightFull.RankArchTorusExpMem
import Q484.HeightFull.RankArchGeneratedCoord
import Q484.HeightFull.RankArchGeneratedScale
import Q484.HeightFull.MarkedOrbitLocalCast
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  {C : AbelianVariety K} {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π]
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K} {r : C.pointsOver ℂ}


local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

open Q484.Height.MarkedUnit

open Q484.AddChange
open Q484.HeightGrid NormedSpace Q484.HeightDisk Q484.Signed.Direct
open Q484.AddGraph Q484.Curve Q484.Main Q484.Local
theorem rankArchGeneratedBaseSite [NumberField K] [IsClosedImmersion e]
    {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (φ₀ : C.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (φ : C.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (sur : Function.Surjective φ₀) (Q : (markedShort g₂ g₃).Point) (sK : ℚˣ)
    (hS : (orbitUnitCast K sK : K) = -2 * markedX Q / markedY Q)
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (pr : G ⟶ T) [IsMonHom pr] (Rstar : schemePoints G O)
    (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) (Function.surjInv sur Q)))
    (p : fieldRows T F →+ C.pointsOver F) (κ : p.ker ≃+ Additive Fˣ)
    (S : C.pointsOver F → fieldRows T F) (hs : ∀ b, p (S b) = b)
    (coord : fieldRows T L → L)
    (axis : ∀ y (t : Lˣ), coord (y + Additive.ofMul (unitPoint K L Unit
      (fun _ => Additive.ofMul t) ≫ m.inc)) = coord y * (t : L))
    (ker : ∀ t, (κ.symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ m.inc))
    (b : C.points)
    (sectionAt : ∀ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul →
      coord (Additive.ofMul (w ≫ actionMilneSection m)) = algebraMap K L (orbitUnitCast K sK : K))
    (hx : p (mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)) = C.extend F b)
    (chart : ∀ y, y ≠ 0 → y ≠ -C.extend F (Function.surjInv sur Q) → ∀ (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C m.Uₐ),
        u ≫ vectorOpenMap C m.Uₐ = y.toMul → S y = Additive.ofMul (u ≫ actionMilneSection m))
    (hb : b ≠ 0) (hn : b ≠ -(Function.surjInv sur Q)) 
    {l : ℕ} [Fact l.Prime] {E : Type} [NontriviallyNormedField E]
    [NormedAlgebra ℚ_[l] E] [CharZero E] [CompleteSpace E]

    (σL : L →+* E) (D : WeierstrassCurve.Affine ℤ) (W T₀ short : PowerSeries ℚ_[l])
    (hw : LongWEquation (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])) W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₀) = PowerSeries.subst (PowerSeries.X*T₀)
      (longField (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])) W))
    (hX : longX W⁻¹ T₀ (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])).b₂ =
      1 + PowerSeries.X^2 * short)
    {I A : Type} [LinearOrder I] [AddCommGroup A]
    (P : I → A) (q t : A → ℚ_[l]) (j : PairIndex I)
    (small : ∀ i, ‖q (P i)‖ ≤ ((l:ℝ)^6)⁻¹)
    (ht : ‖orbitTq P q t j‖ ≤ twistRadius l)
    (logp : ℚ_[l] → ℚ_[l]) (dRatio : ℚ_[l]) (rad : ℝ)
    (hg : ‖logp (dRatio / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j‖ < rad)
    (hr : rad < (l:ℝ)^(-(1:ℝ)/((l:ℝ)-1)))
    (base : σL (coord (mapFieldPoints pr (restrictPoints G (fieldPointArrow K L) Rstar))) /
      algebraMap ℚ_[l] E (((sK : ℚ) : ℚ_[l]) * orbitΘ P q (bernardiSum short) j * exp (-orbitTq P q t j)) =
      algebraMap ℚ_[l] E (exp (logp (dRatio / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j))) :
    let f := algebraMap ℚ_[l] E
    let σ := σL.comp (algebraMap F L)
    let M₀ := WeierstrassCurve.map D (Int.castRingHom F)
    let M := longX (PowerSeries.map f W)⁻¹ (PowerSeries.map f T₀) (M₀.map σ).b₂
    let y := mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)
    let sF := -2 * markedX (φ (C.extend F (Function.surjInv sur Q))) /
      markedY (φ (C.extend F (Function.surjInv sur Q)))
    let x := f (q (P j.val.1))
    let w := f (q (P j.val.2))
    let gamma := f (logp (dRatio / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j)
    ‖gamma‖ < rad ∧ σ (sF * (markedCoordinate p κ S hs y : F)) /
      (σ sF * ((x+w)*hValue (sigmaSeries M) (x+w)) /
      (x*hValue (sigmaSeries M) x*(w*hValue (sigmaSeries M) w)) *
        exp (-f (t (P j.val.1))*w)) = exp gamma := by
  intro f σ M₀ M y sF x w gamma
  let B := WeierstrassCurve.map D (Int.castRingHom ℚ_[l])
  have h (a : ℤ) : ‖Int.castRingHom ℚ_[l] a‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
  obtain ⟨hΘ,sum,htneg⟩ := rankArchGeneratedTheta l B W T₀ (h D.a₁) (h D.a₂) (h D.a₃)
    (h D.a₄) (h D.a₆) hw hflow short hX P q t j small ht
  have eq : f B.b₂ = (M₀.map σ).b₂ := by
    simp only [B,M₀,WeierstrassCurve.map_b₂,Int.coe_castRingHom,map_intCast]
  have v := rankArchGeneratedCoordBase (e:=e) g₂ g₃ φ₀ inj₀ compat₀ φ compat sur Q sK hS
    pr Rstar m p κ S hs coord axis ker b sectionAt hx chart hb hn σL σ rfl
    (orbitΘ P q (bernardiSum short) j) (q (P j.val.1)) (q (P j.val.2)) (t (P j.val.1))
    _ rad hg hr htneg (sigmaSeries (longX W⁻¹ T₀ B.b₂)) hΘ sum base
  have hmap : PowerSeries.map f (sigmaSeries (longX W⁻¹ T₀ B.b₂)) = sigmaSeries M := by
    rw [psiSigma_map,longX_map,series_inverse_map,eq]
  dsimp only at v
  rw [show algebraMap ℚ_[l] E = f from rfl,hmap] at v
  exact v
#print axioms rankArchGeneratedBaseSite
end Q484.HeightFull
