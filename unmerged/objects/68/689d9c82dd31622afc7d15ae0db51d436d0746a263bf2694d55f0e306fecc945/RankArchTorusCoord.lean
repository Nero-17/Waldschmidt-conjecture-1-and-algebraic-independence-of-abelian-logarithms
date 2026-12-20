import Q484.HeightFull.MarkedOrbitMilneRow
import Q484.HeightFull.MarkedUnitSection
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

theorem rankArchTorusCoord {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → G) (hs : ∀ b, p (S b) = b)
    (x : G) (coord : G → F)
    (axis : ∀ u t, coord (u + (κ.symm t).val) = coord u * (t.toMul : F))
    (s : F) (sectionAt : coord (S (p x)) = s) :
    coord x = s * (markedCoordinate p κ S hs x : F) := by
  let d : p.ker := ⟨x - S (p x),by change p _ = 0; rw [map_sub,hs,sub_self]⟩
  have h := axis (S (p x)) (κ d)
  rw [κ.symm_apply_apply,sectionAt] at h
  have e : S (p x) + d.val = x := by change S (p x) + (x - S (p x)) = x; abel
  rw [e] at h
  exact h

theorem rankArchTorusCoordMilne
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
      S (C.extend L b) = Additive.ofMul (w ≫ actionMilneSection m)) :
    coord x = algebraMap K L (s : K) * (markedCoordinate p κ S hs x : L) := by
  refine rankArchTorusCoord p κ S hs x coord ?_ _ ?_
  · intro u t
    rw [ker]
    exact axis u t.toMul
  · obtain ⟨w,hw,hsw⟩ := chart
    rw [hx,hsw]
    exact sectionAt w hw

#print axioms rankArchTorusCoordMilne
end Q484.HeightFull
