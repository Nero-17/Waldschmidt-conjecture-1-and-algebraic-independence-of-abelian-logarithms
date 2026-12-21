import Q484.CrystalFull.JetModelSourceCard

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Polynomial WeierstrassCurve.Affine

variable {A F : Type} [CommRing A] [IsLocalRing A] [Field F]
    [DecidableEq (ResidueField A)] [DecidableEq F]
    (ι : A →+* F) (E : WeierstrassCurve F) (D : WeierstrassCurve (ResidueField A)) (N : ℕ)

/-- Affine coordinates of integral torsion sections over the nonzero labels. -/
def JetModelStrictSections : Prop :=
  ∀ T : D.toAffine.Point, N • T = 0 → T ≠ 0 →
    ∃ x y : A, residue A x = affineCoords D.toAffine T false ∧
      residue A y = affineCoords D.toAffine T true ∧
      ∃ p : E.toAffine.Nonsingular (ι x) (ι y),
        N • (Point.some _ _ p : E.toAffine.Point) = 0

theorem jetModelStrictCharts (sections : JetModelStrictSections ι E D N) :
    JetModelSourceCharts ι E D N := by
  intro T ht nt
  obtain ⟨x,y,hx,hy,p,hp⟩ := sections T ht nt
  refine ⟨X,1,C x,C y,0,monic_X,by simp,by simp,by simp,?_,?_,?_⟩
  · simpa only [eval₂_C,eval₂_one,div_one] using hx
  · simpa only [eval₂_C,eval₂_one,div_one] using hy
  intro z _ _
  rw [eval₂_C,eval₂_C,eval₂_one,div_one,div_one]
  exact ⟨p,hp⟩

theorem jetModelStrictFromPoints
    (r : E.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue ι (residue A) E D r)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 → T ≠ 0 →
      ∃ P : E.toAffine.Point, N • P = 0 ∧ r P = T) :
    JetModelStrictSections ι E D N := by
  intro T ht nt
  obtain ⟨P,hP,h⟩ := lift T ht nt
  have np : r P ≠ 0 := h.trans_ne nt
  obtain ⟨x,y,hx,hy,rx,ry⟩ := jetSection_coords ι (residue A) E D r hr P np
  rw [h] at rx ry
  refine ⟨x,y,rx,ry,?_⟩
  cases P with
  | zero => exact (np hr.origin).elim
  | some a b p =>
    change ι x = a at hx
    change ι y = b at hy
    rw [hx,hy]
    exact ⟨p,hP⟩

theorem jetModelStrictIff [HenselianRing A (maximalIdeal A)]
    (r : E.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue ι (residue A) E D r) :
    JetModelSourceCharts ι E D N ↔ JetModelStrictSections ι E D N := by
  refine ⟨fun chart => jetModelStrictFromPoints ι E D N r hr ?_,jetModelStrictCharts ι E D N⟩
  exact fun T ht _ => jetModelSourceLift ι E D N r hr chart T ht

end Q484.CrystalFull
