import Q484.Unnumbered.ChordStalkN6
import Q484.Unnumbered.ChordBaseOpenN6
import Q484.Unnumbered.OmegaPointValueN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 1800000
local notation "Ω" => AlgebraicClosure ℚ

theorem chordOnOpenN6 (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    [CharZero (powerBaseObject E).variety.left.functionField]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    (y : (powerBaseObject E).pointsOver (powerBaseObject E).variety.left.functionField)
    (hf : y.toMul.left = (powerBaseObject E).variety.left.fromSpecStalk
      (genericPoint (powerBaseObject E).variety.left))
    (U : (powerBaseObject E).variety.left.Opens)
    (s : Fin 3 → Γ((powerBaseObject E).variety.left,U))
    (hu : genericPoint (powerBaseObject E).variety.left ∈ U)
    (hs : ∀ i, (powerBaseObject E).variety.left.presheaf.germ U _ hu (s i) =
      (c.rep _ (omegaForget E y)).val i)
    (u v : (powerBaseObject E).points)
    (a : pointSupport (powerBaseObject E).variety u.toMul ∈ U)
    (b : pointSupport (powerBaseObject E).variety v.toMul ∈ U)
    (ne : v - u ≠ 0) :
    chordCleared (c.rep Ω ((extendedPoints E).symm (v-u))).val
      (fun i => sectionValue U (s i) u.toMul.left a)
      (fun i => sectionValue U (s i) v.toMul.left b) := by
  let A := powerBaseObject E
  let F := A.variety.left.functionField
  let x := v-u
  have he : u.toMul ≫ pointTranslation x = v.toMul := by
    let t : A.variety ⟶ fieldSource Ω := Over.homMk A.variety.hom (Category.comp_id _)
    have ht : u.toMul ≫ t = 𝟙 _ := Over.OverMorphism.ext (Over.w u.toMul)
    change u.toMul ≫ ((t ≫ x.toMul) * 𝟙 _) = v.toMul
    rw [MonObj.comp_mul, ← Category.assoc, ht, Category.id_comp, Category.comp_id]
    exact congrArg Additive.toMul (show x + u = v from sub_add_cancel v u)
  have hg : u.toMul.left ≫ (pointTranslation x).left = v.toMul.left :=
    congrArg Over.Hom.left he
  have hb : (u.toMul.left ≫ (pointTranslation x).left) (⊥ : PrimeSpectrum Ω) ∈ U := by
    rw [hg]
    exact b
  have hη : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint A.variety.left := by
    rw [hf, Subsingleton.elim (α := PrimeSpectrum F) (⊥ : PrimeSpectrum F)
      (IsLocalRing.closedPoint (A.variety.left.presheaf.stalk (genericPoint A.variety.left)))]
    exact Scheme.fromSpecStalk_closedPoint
  have hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U := hη.symm ▸ hu
  have hz : (y.toMul.left ≫ (pointTranslation x).left) (⊥ : PrimeSpectrum F) ∈ U :=
    (translation_generic_point E y hη x).symm ▸ hu
  have eq := chord_stalk E c y hf x ((omega_point_z_ne_zero E c x).mpr ne) U s hy hz hu hs
  have r := chordBaseOpenN6 A.variety y.toMul.left hη (Over.w y.toMul)
    (pointTranslation x).left U (c.rep Ω ((extendedPoints E).symm x)).val s hy hz eq u.toMul a hb
  simpa only [hg] using r

#print axioms chordOnOpenN6
end
end Q484.Unnumbered
