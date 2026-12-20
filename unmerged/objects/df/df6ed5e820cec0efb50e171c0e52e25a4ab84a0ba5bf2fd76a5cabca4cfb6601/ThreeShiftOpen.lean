import Q484.MixedSlots.ThreeShiftActual
import Q484.JointCrystal.CurveTate

namespace Q484.MixedSlots
open Q484.Crystal Q484.Height Q484.JointCrystal Filter
attribute [local instance] primeFact
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : WeierstrassCurve.Affine K}

theorem threeShiftOpen (d : CurveBetti E L) (ho : IsOpen (Set.range d.tate)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ u : Fin 5 → ℤ,
      ∃ γ, d.finiteMatrix p.val p.property.ne_zero γ =
        fiveShears (fun i => (u i : ZMod p.val)) := by
  filter_upwards [glReduction_open_image d.tate ho] with p hp
  intro u
  let A := fiveShears (fun i => (u i : ZMod p.val))
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [show A.det = 1 from fiveShears_det _]
    exact isUnit_one)
  obtain ⟨g,hg⟩ := hp hu.unit
  refine ⟨g,?_⟩
  have he : (glReduction p.val (d.tate g p)).val =
      d.finiteMatrix p.val p.property.ne_zero g := by
    let h : p.val ∣ p.val^1 := by simp
    rw [← d.finiteReduce p.property.ne_zero (pow_ne_zero 1 p.property.ne_zero) h g,
      ← d.tateSpec g p 1]
    apply Matrix.ext
    intro i l
    exact (tateOne (d.tateMatrix g p i l)).symm
  exact he.symm.trans (congrArg Units.val hg)

#print axioms threeShiftOpen
end Q484.MixedSlots
