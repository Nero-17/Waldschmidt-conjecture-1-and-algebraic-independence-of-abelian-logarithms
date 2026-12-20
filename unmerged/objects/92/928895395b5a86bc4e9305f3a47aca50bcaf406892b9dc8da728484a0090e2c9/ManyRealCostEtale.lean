import Q484.CrystalFull.JetModelEtaleTorsion
import Q484.JointCrystal.ManyRealCostTorsion
import Q484.HeightFull.StrictBase
import Q484.HeightFull.LocalIndex
import Q484.HeightFull.BaseBadSet
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Height Q484.Division IntermediateField
open IsLocalRing WeierstrassCurve.Affine NumberField
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [DecidableEq L] [IsGalois K L] [IsAlgClosed L]

theorem many_real_cost_etale (E : WeierstrassCurve.Affine K)
    (N : ℕ) (H : IntermediateField K L)
    {O : Type} [CommRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
    [Algebra O H] (W : WeierstrassCurve O)
    (hw : (W.map ((algebraMap H L).comp (algebraMap O H))).toAffine = E.baseChange L)
    (et : JetModelEtaleTorsion W N) :
    IntermediateField.fixedField (markedStabilizer K L N (0 : (E.baseChange L).Point)) ≤ H := by
  letI : Algebra O L := ((algebraMap H L).comp (algebraMap O H)).toAlgebra
  have coords : ∀ (C : WeierstrassCurve.Affine L) (_ : C = (W.map (algebraMap O L)).toAffine),
      ∀ P : C.Point, N • P = 0 → P ≠ 0 → ∀ b, affineCoords C P b ∈ H := by
    rintro _ rfl P hp hne b
    obtain ⟨B,_,_,_,_,_,x,y,reps⟩ := et
    obtain ⟨e,xy⟩ := reps L
    obtain ⟨f,hf⟩ := e.surjective ⟨P,hp,hne⟩
    obtain ⟨s,hs⟩ := etale_point_split f
    obtain ⟨hx,hy⟩ := xy f
    rw [hf] at hx hy
    cases b
    · rw [← show f x = affineCoords _ P false from hx,← hs]
      exact (algebraMap O H (s x)).property
    · rw [← show f y = affineCoords _ P true from hy,← hs]
      exact (algebraMap O H (s y)).property
  intro z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup H, mem_fixedField_iff]
  intro g hg
  apply (mem_fixedField_iff _ z).mp hz g
  apply mem_markedStabilizer.mpr
  intro P hp
  rw [smul_zero] at hp
  cases P with
  | zero => exact smul_zero g
  | some x y p =>
    have h := coords _ hw.symm (.some x y p) hp (by intro h; cases h)
    change Point.map (W' := E) g.toAlgHom (Point.some x y p) = Point.some x y p
    rw [Point.map_some,Point.some.injEq]
    exact ⟨(mem_fixingSubgroup_iff _ _).mp hg x (h false),
      (mem_fixingSubgroup_iff _ _).mp hg y (h true)⟩

end Q484.JointCrystal
