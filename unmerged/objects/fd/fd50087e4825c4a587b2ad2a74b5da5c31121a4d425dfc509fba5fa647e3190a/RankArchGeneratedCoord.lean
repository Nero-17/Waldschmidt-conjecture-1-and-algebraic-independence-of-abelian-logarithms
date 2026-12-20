import Q484.HeightFull.RankArchTorusAxisChange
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
theorem rankArchGeneratedCoord {F : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (pr : G ⟶ T) [IsMonHom pr] (Rstar : schemePoints G O)
    (P : C.points) (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (p : fieldRows T F →+ C.pointsOver F) (κ : p.ker ≃+ Additive Fˣ)
    (S : C.pointsOver F → fieldRows T F) (hs : ∀ b, p (S b) = b)
    (coord : fieldRows T L → L)
    (axis : ∀ y (t : Lˣ), coord (y + Additive.ofMul (unitPoint K L Unit
      (fun _ => Additive.ofMul t) ≫ m.inc)) = coord y * (t : L))
    (ker : ∀ t, (κ.symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ m.inc))
    (s : Kˣ) (b : C.points)
    (sectionAt : ∀ w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      w ≫ vectorOpenMap C m.Uₐ = fieldPointArrow K L ≫ b.toMul →
      coord (Additive.ofMul (w ≫ actionMilneSection m)) = algebraMap K L (s : K))
    (hx : p (mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)) = C.extend F b)
    (chart : ∀ y, y ≠ 0 → y ≠ -C.extend F P → ∀ (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C m.Uₐ),
        u ≫ vectorOpenMap C m.Uₐ = y.toMul → S y = Additive.ofMul (u ≫ actionMilneSection m))
    (hb : b ≠ 0) (hn : b ≠ -P) :
    coord (mapFieldPoints pr (restrictPoints G (fieldPointArrow K L) Rstar)) =
      algebraMap F L (algebraMap K F (s : K) * (markedCoordinate p κ S hs
        (mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)) : F)) := by
  let u := changeArrow (IsScalarTower.toAlgHom K F L)
  have hc : u ≫ fieldPointArrow K F = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w u
  let x := mapFieldPoints pr (restrictPoints G (fieldPointArrow K F) Rstar)
  have hxL : restrictPoints T u x = mapFieldPoints pr (restrictPoints G (fieldPointArrow K L) Rstar) := by
    apply Additive.toMul.injective
    change u ≫ (fieldPointArrow K F ≫ Rstar.toMul) ≫ pr = (fieldPointArrow K L ≫ Rstar.toMul) ≫ pr
    rw [Category.assoc,Category.assoc,← Category.assoc u,hc]
  have hk (t : Fˣ) : restrictPoints T u (κ.symm (Additive.ofMul t)).val =
      Additive.ofMul (unitPoint K L Unit (fun _ =>
        Additive.ofMul (Units.map (algebraMap F L).toMonoidHom t)) ≫ m.inc) := by
    rw [ker]
    apply Additive.toMul.injective
    change u ≫ unitPoint K F Unit (fun _ => Additive.ofMul t) ≫ m.inc = _
    unfold u
    rw [← Category.assoc,rankArchTorusAxisChange K F L]
    rfl
  have hsec : coord (restrictPoints T u (S (p x))) = algebraMap K L (s : K) := by
    obtain ⟨v,hv,_⟩ := markedOrbitChart π P b hb hn m
    have hw : (fieldPointArrow K F ≫ v) ≫ vectorOpenMap C m.Uₐ =
        fieldPointArrow K F ≫ b.toMul := by rw [Category.assoc,hv]
    change p x = _ at hx
    have hbF : C.extend F b ≠ 0 := fun h =>
      hb (C.extend_injective F (h.trans (map_zero (C.extend F)).symm))
    have hnF : C.extend F b ≠ -C.extend F P := fun h =>
      hn (C.extend_injective F (h.trans (map_neg (C.extend F) P).symm))
    rw [hx,chart (C.extend F b) hbF hnF _ hw]
    have he : restrictPoints T u (Additive.ofMul ((fieldPointArrow K F ≫ v) ≫ actionMilneSection m)) =
        Additive.ofMul ((u ≫ fieldPointArrow K F ≫ v) ≫ actionMilneSection m) := by
      apply Additive.toMul.injective
      exact (Category.assoc u _ _).symm
    rw [he]
    apply sectionAt
    rw [Category.assoc,hw,← Category.assoc,hc]
  let d : p.ker := ⟨x - S (p x),by change p _ = 0; rw [map_sub,hs,sub_self]⟩
  have he : S (p x) + (κ.symm (Additive.ofMul (κ d).toMul)).val = x := by
    change S (p x) + (κ.symm (κ d)).val = x
    rw [κ.symm_apply_apply]
    change S (p x) + (x - S (p x)) = x
    abel
  have er := congrArg (restrictPoints T u) he
  rw [map_add,hk] at er
  rw [← hxL,← er,axis,hsec,map_mul,← IsScalarTower.algebraMap_apply K F L]
  rfl
#print axioms rankArchGeneratedCoord
end Q484.HeightFull
