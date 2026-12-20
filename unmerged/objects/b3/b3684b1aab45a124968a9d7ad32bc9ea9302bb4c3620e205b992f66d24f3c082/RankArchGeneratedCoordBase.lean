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
open Q484.HeightGrid NormedSpace
open Q484.AddGraph Q484.Curve Q484.Main Q484.Local
theorem rankArchGeneratedCoordBase [NumberField K] [IsClosedImmersion e]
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
    (σL : L →+* E) (σ : F →+* E) (hσ : σL.comp (algebraMap F L) = σ)
    (Θ z q t gamma : ℚ_[l]) (rad : ℝ)
    (hg : ‖gamma‖ < rad) (hr : rad < (l:ℝ)^(-(1:ℝ)/((l:ℝ)-1)))
    (ht : ‖-(t*q)‖ ≤ twistRadius l)
    (Z : PowerSeries ℚ_[l])
    (hΘ : Θ = ((z+q)*hValue Z (z+q))/(z*hValue Z z*(q*hValue Z q)))
    (sum : ∀ y, y = z ∨ y = q ∨ y = z+q → Summable (fun n : ℕ => Z.coeff n * y^n))
    (base : σL (coord (mapFieldPoints pr (restrictPoints G (fieldPointArrow K L) Rstar))) /
      algebraMap ℚ_[l] E (((sK : ℚ) : ℚ_[l])*Θ*exp (-(t*q))) =
      algebraMap ℚ_[l] E (exp gamma)) :
    let f := algebraMap ℚ_[l] E
    let U := PowerSeries.map f Z
    let y := mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)
    let sF := -2 * markedX (φ (C.extend F (Function.surjInv sur Q))) /
      markedY (φ (C.extend F (Function.surjInv sur Q)))
    ‖f gamma‖ < rad ∧ σ (sF * (markedCoordinate p κ S hs y : F)) /
      (σ sF * ((f z+f q)*hValue U (f z+f q)) /
      (f z*hValue U (f z)*(f q*hValue U (f q))) * exp (-f t*f q)) = exp (f gamma) := by
  intro f U y sF
  have hscale : σ sF = algebraMap ℚ_[l] E ((sK : ℚ) : ℚ_[l]) := by
    unfold sF
    rw [rankArchGeneratedScale e g₂ g₃ φ₀ inj₀ compat₀ φ compat,Function.surjInv_eq sur,← hS]
    exact orbitUnitCast_map (σ.comp (algebraMap K F)) _ sK
  have hcoord := rankArchGeneratedScaleCoord (e:=e) g₂ g₃ φ₀ inj₀ compat₀ φ compat sur Q sK hS
    pr Rstar m p κ S hs coord axis ker b sectionAt hx chart hb hn
  rw [hcoord,← RingHom.comp_apply,hσ] at base
  exact rankArchLongBaseMap σ _ sF (markedCoordinate p κ S hs y : F) _ Θ z q t gamma rad hg ht
    (rankArchTorusExpMem l gamma (hg.trans hr)) rfl hscale Z hΘ sum base
#print axioms rankArchGeneratedCoordBase
end Q484.HeightFull
