import Q484.JointCrystal.ManyNodeTorsionField
import Q484.Height.WeierstrassKernel

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Upper Q484.CrystalFull
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1200000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} (d : CurveBetti W L) (N : ℕ) [NeZero N]

theorem threeShiftKernel :
    (manyNodeLetterAct (E := fun _ : Option Empty => W) (fun _ => d) N
      (NeZero.ne N)).ker = weierstrassKernel W L N := by
  ext g
  constructor
  · intro hg
    change ∀ z : killedBy N (WeierstrassCurve.Affine.Point (W.baseChange L)),
      g • z.val = z.val
    intro z
    let p : ManyNodePoints (fun _ : Option Empty => W) L N := fun _ _ => z
    obtain ⟨u,hu⟩ := (manyNodeDecode (E := fun _ : Option Empty => W) (fun _ => d) N).surjective p
    have h := manyNodeDecode_act (E := fun _ : Option Empty => W) (fun _ => d) N g u none 0
    rw [MonoidHom.mem_ker.mp hg, show (1 : CoordinateAut (Letter Empty) N) u = u from rfl, hu] at h
    exact congrArg Subtype.val h.symm
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply manyNodeLetterAct_fixed
    exact fun _ z => hg z

variable [IsGalois K L]

include d in
theorem threeShiftField :
    let A := IntermediateField.fixedField (weierstrassKernel W L N)
    FiniteDimensional K A ∧ Normal K A ∧ A.fixingSubgroup = weierstrassKernel W L N ∧
      Module.finrank K A ≤ N ^ 4 := by
  have h := manyNodeTorsionField (E := fun _ : Option Empty => W) (fun _ => d) N
  rw [← threeShiftKernel d N]
  simpa only [Fintype.card_empty, Nat.zero_add, Nat.mul_one] using h

include d in
theorem threeShiftFieldFixed (M : IntermediateField K L) [Normal K M]
    (sub : IntermediateField.fixedField (weierstrassKernel W L N) ≤ M)
    (g : L ≃ₐ[K] L) (hg : g.restrictNormal M = 1) :
    ∀ z : killedBy N (WeierstrassCurve.Affine.Point (W.baseChange L)), g • z.val = z.val := by
  change g ∈ weierstrassKernel W L N
  rw [← (threeShiftField d N).2.2.1, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let u : M := ⟨x, sub hx⟩
  have he := g.restrictNormal_commutes M u
  rw [hg] at he
  exact he.symm

#print axioms threeShiftKernel
#print axioms threeShiftField
#print axioms threeShiftFieldFixed
end Q484.MixedSlots
