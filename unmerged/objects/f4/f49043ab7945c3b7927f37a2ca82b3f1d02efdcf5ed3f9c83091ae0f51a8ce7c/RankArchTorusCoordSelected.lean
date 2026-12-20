import Q484.HeightFull.RankArchTorusCoordTower
import Q484.HeightFull.RankArchTorusAxisChange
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
theorem rankArchTorusCoordSelected {F : Type} [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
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
    (hb : b ≠ 0) (hn : b ≠ -P) :
    algebraMap L F (coord x) = algebraMap K F (s : K) * (markedCoordinate p' κ' S' hs'
      (restrictPoints T (changeArrow (IsScalarTower.toAlgHom K L F)) x) : F) := by
  obtain ⟨S,hs,_,chart⟩ := rankArchTorusSection P m p hp onto
  exact rankArchTorusCoordTower m p κ S hs x coord axis ker s b sectionAt hx (chart b hb hn)
    p' κ' S' hs' ker' hp hp' chart' (rankArchTorusAxisChange K L F)

#print axioms rankArchTorusCoordSelected
end Q484.HeightFull
