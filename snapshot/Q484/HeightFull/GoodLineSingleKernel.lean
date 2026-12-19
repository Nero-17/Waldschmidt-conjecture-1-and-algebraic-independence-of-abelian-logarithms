import Q484.HeightFull.GoodLinePullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {Y Z : Over (Spec (.of R))} {B S : Over (Spec (.of K))}
local notation "F" => (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))

theorem goodLineSingleKernel [GrpObj Z] [IsCommMonObj Z] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj B] [IsCommMonObj B]
    (pr : Z ⟶ Y) [IsMonHom pr] (L : Over Z.left)
    (rigid : schemeTorus R Unit ≅ pullback (lineProjection Z L) (1 : Over.mk (𝟙 _) ⟶ Z))
    (d : B ≅ (F).obj Y) [IsMonHom d.hom]
    (f : S ⟶ B) (q : (F).obj (lineFactor Z L) ⟶ S)
    (hs : IsPullback ((F).map (lineProjection Z L)) q ((F).map pr ≫ d.inv) f)
    (b : schemeTorus K Unit ⟶ S)
    (hb : torusLift R K Unit ≫ (F).map (goodLineAxis rigid) ≫ q = b) :
    IsPullback b (lineBase _) f 1 := by
  have h := baseChangeKernel (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (lineProjection Z L) (goodLineAxis rigid) (lineBase _) (goodLineAxis_kernel rigid)
    (torusBaseChangeIso R K Unit)
  have ht := h.paste_horiz hs.flip
  have hz : (1 : Over.mk (𝟙 _) ⟶ (F).obj Z) ≫ (F).map pr ≫ d.inv = 1 := by
    apply (cancel_mono d.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonObj.one_comp, MonObj.one_comp]
  rw [torusBaseChangeIso_hom, Category.assoc, hb, hz] at ht
  exact ht.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (lineBase_unique _ _) (by simp) (by simp)

end Q484.Height
