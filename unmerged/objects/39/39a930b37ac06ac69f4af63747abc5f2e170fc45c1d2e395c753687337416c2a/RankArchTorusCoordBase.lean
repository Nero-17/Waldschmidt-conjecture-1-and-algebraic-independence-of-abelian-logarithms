import Q484.HeightFull.RankArchTorusCoordSelected
import Q484.HeightFull.RankArchLongBaseMap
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
theorem rankArchTorusCoordBase {F : Type} [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    (P : C.points) (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (p : fieldRows T L →+ C.pointsOver L) (κ : p.ker ≃+ Additive Lˣ)
    (onto : Function.Surjective p)
    (x : fieldRows T L) (coord : fieldRows T L → L)
    (axis : ∀ y (t : Lˣ), coord (y + Additive.ofMul (unitPoint K L Unit
      (fun _ => Additive.ofMul t) ≫ m.inc)) = coord y * (t : L))
    (ker : ∀ t, (κ.symm t).val = Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ m.inc))
    (s : Kˣ) (b : C.points)
    (sectionAt : ∀ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul →
      coord (Additive.ofMul (w ≫ actionMilneSection m)) = algebraMap K L (s : K))
    (hx : p x = C.extend L b)
    (p' : fieldRows T F →+ C.pointsOver F) (κ' : p'.ker ≃+ Additive Fˣ)
    (S' : C.pointsOver F → fieldRows T F) (hs' : ∀ b, p' (S' b) = b)
    (ker' : ∀ t, (κ'.symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ m.inc))
    (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (hp' : ∀ y, (p' y).toMul = y.toMul ≫ π)
    (chart' : ∀ y (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C m.Uₐ),
        u ≫ vectorOpenMap C m.Uₐ = y.toMul → S' y = Additive.ofMul (u ≫ actionMilneSection m))
    (hb : b ≠ 0) (hn : b ≠ -P)
    {l : ℕ} [Fact l.Prime] {E : Type} [NontriviallyNormedField E]
    [NormedAlgebra ℚ_[l] E] [CharZero E] [CompleteSpace E] (σ : F →+* E)
    (smallS Θ z q t gamma : ℚ_[l]) (rad : ℝ)
    (hg : ‖gamma‖ < rad) (ht : ‖-(t*q)‖ ≤ twistRadius l)
    (hmem : gamma ∈ Metric.eball (0 : ℚ_[l]) (expSeries ℚ_[l] ℚ_[l]).radius)
    (hscale : σ (algebraMap K F (s : K)) = algebraMap ℚ_[l] E smallS)
    (Z : PowerSeries ℚ_[l])
    (hΘ : Θ = ((z+q)*hValue Z (z+q))/(z*hValue Z z*(q*hValue Z q)))
    (sum : ∀ y, y = z ∨ y = q ∨ y = z+q → Summable (fun n : ℕ => Z.coeff n * y^n))
    (base : σ (algebraMap L F (coord x)) / algebraMap ℚ_[l] E (smallS*Θ*exp (-(t*q))) =
      algebraMap ℚ_[l] E (exp gamma)) :
    let f := algebraMap ℚ_[l] E
    let U := PowerSeries.map f Z
    let y := restrictPoints T (changeArrow (IsScalarTower.toAlgHom K L F)) x
    let sF := algebraMap K F (s : K)
    ‖f gamma‖ < rad ∧ σ (sF * (markedCoordinate p' κ' S' hs' y : F)) /
      (σ sF * ((f z+f q)*hValue U (f z+f q)) /
      (f z*hValue U (f z)*(f q*hValue U (f q))) * exp (-f t*f q)) = exp (f gamma) := by
  have hcoord := rankArchTorusCoordSelected P m p κ onto x coord axis ker s b sectionAt hx
    p' κ' S' hs' ker' hp hp' chart' hb hn
  exact rankArchLongBaseMap σ _ _ _ smallS Θ z q t gamma rad hg ht hmem hcoord hscale Z hΘ sum base
#print axioms rankArchTorusCoordBase
end Q484.HeightFull
