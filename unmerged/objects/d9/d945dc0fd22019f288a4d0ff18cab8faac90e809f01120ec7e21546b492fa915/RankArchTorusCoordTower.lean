import Q484.HeightFull.RankArchTorusCoord
import Q484.HeightFull.RankArchTorusSection
import Q484.HeightFull.MarkedUnitSectionBaseChange
import Q484.HeightFull.MarkedArchChange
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
theorem rankArchTorusCoordTower {F : Type} [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    (m : ActionMilneModel (C:=C) π e r)
    (p : fieldRows T L →+ C.pointsOver L) (κ : p.ker ≃+ Additive Lˣ)
    (S : C.pointsOver L → fieldRows T L) (hs : ∀ b, p (S b) = b)
    (x : fieldRows T L) (coord : fieldRows T L → L)
    (axis : ∀ y (t : Lˣ), coord (y + Additive.ofMul (unitPoint K L Unit
      (fun _ => Additive.ofMul t) ≫ m.inc)) = coord y * (t : L))
    (ker : ∀ t, (κ.symm t).val = Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ m.inc))
    (s : Kˣ) (b : C.points)
    (sectionAt : ∀ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul →
      coord (Additive.ofMul (w ≫ actionMilneSection m)) = algebraMap K L (s : K))
    (hx : p x = C.extend L b)
    (chart : ∃ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul ∧
      S (C.extend L b) = Additive.ofMul (w ≫ actionMilneSection m))
    (p' : fieldRows T F →+ C.pointsOver F) (κ' : p'.ker ≃+ Additive Fˣ)
    (S' : C.pointsOver F → fieldRows T F) (hs' : ∀ b, p' (S' b) = b)
    (ker' : ∀ t, (κ'.symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ m.inc))
    (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (hp' : ∀ y, (p' y).toMul = y.toMul ≫ π)
    (chart' : ∀ y (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C m.Uₐ),
        u ≫ vectorOpenMap C m.Uₐ = y.toMul → S' y = Additive.ofMul (u ≫ actionMilneSection m))
    (hchange : ∀ t : Additive Lˣ, changeArrow (IsScalarTower.toAlgHom K L F) ≫
      unitPoint K L Unit (fun _ => t) = unitPoint K F Unit
      (fun _ => Additive.ofMul (Units.map (algebraMap L F).toMonoidHom t.toMul))) :
    algebraMap L F (coord x) = algebraMap K F (s : K) * (markedCoordinate p' κ' S' hs'
      (restrictPoints T (changeArrow (IsScalarTower.toAlgHom K L F)) x) : F) := by
  let u := changeArrow (IsScalarTower.toAlgHom K L F)
  have hk (t : Lˣ) : restrictPoints T u (κ.symm (Additive.ofMul t)).val =
      (κ'.symm (Additive.ofMul (Units.map (algebraMap L F).toMonoidHom t))).val := by
    rw [ker,ker']
    apply Additive.toMul.injective
    change u ≫ unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ m.inc = _
    unfold u
    rw [← Category.assoc,hchange]
    rfl
  have hproj : restrictPoints C.variety u (p x) = p' (restrictPoints T u x) := by
    apply Additive.toMul.injective
    rw [hp']
    change u ≫ (p x).toMul = (u ≫ x.toMul) ≫ π
    rw [hp,Category.assoc]
  have hsec : restrictPoints T u (S (p x)) = S' (restrictPoints C.variety u (p x)) := by
    obtain ⟨w,hw,hS⟩ := chart
    rw [hx,hS]
    rw [chart' _ (u ≫ w) (by rw [Category.assoc,hw]; rfl)]
    apply Additive.toMul.injective
    exact (Category.assoc u w (actionMilneSection m)).symm
  have eq := markedCoordinate_baseChange p κ S hs p' κ' S' hs' (algebraMap L F)
    (restrictPoints C.variety u) (restrictPoints T u) hk x hproj hsec
  rw [rankArchTorusCoordMilne m p κ S hs x coord axis ker s b sectionAt hx chart,
    map_mul,IsScalarTower.algebraMap_apply K L F,eq]
  rfl
#print axioms rankArchTorusCoordTower
end Q484.HeightFull
