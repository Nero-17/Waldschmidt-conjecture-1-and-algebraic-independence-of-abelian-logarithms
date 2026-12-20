import Q484.JointCrystal.ManyPairVector
import Q484.SingleCrystal.ChainVectorModel
import Q484.JointCrystal.ManyPairGrid

namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjectionData Q484.Geometry WeierstrassCurve.Affine
open scoped Classical
open scoped CategoryTheory.MonObj
open Q484.HeightFull Q484.AddSection Q484.AddGraph
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)

theorem manyPairVectorModel_eq (u : killedBy N (M.A.pointsOver F)) :
    M.value (M.pure β u.val) = manyPairVector M.E M.e M.s M.k M.c N u.val := by
  obtain ⟨hp,hz⟩ := manyNodeVectorPure M.E M.e β u
  unfold ManyNodeVectorModel.pure
  rw [dif_pos (show N • u.val = 0 from u.property)]
  unfold manyPairVector
  rw [chartLift_eq M.E M.e M.s (NeZero.ne N) u.val _ hp hz]
  rfl

include inj in
theorem manyPairVectorModel_act
    (he : ∀ (g : F ≃ₐ[K] F) y, φ (g • y) = Point.map (W' := W) g.toAlgHom (φ y))
    (g : F ≃ₐ[K] F) (u v : killedBy N (M.A.pointsOver F))
    (h : φ v.val = Point.map (W' := W) g.toAlgHom (φ u.val)) :
    g (M.value (M.pure β u.val)) = M.value (M.pure β v.val) := by
  rw [manyPairVectorModel_eq M β u,manyPairVectorModel_eq M β v,
    inj (h.trans (he g u.val).symm)]
  exact manyPairVector_act M.E M.e M.s M.k M.c N M.hs (NeZero.ne N) g u.val

include inj β in
theorem manyPairVectorModel_lift {L : Type} [Field L] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] [DecidableEq L]
    (basis : killedBy N (W.baseChange L).Point ≃+ ZMod N × ZMod N) :
    ∃ q : killedBy N (W.baseChange F).Point → killedBy N (M.A.pointsOver F),
      ∀ p, φ (q p).val = p.val := by
  let f := Point.map (W' := W) (IsScalarTower.toAlgHom K F L)
  have hf : Function.Injective f := Point.map_injective (W' := W) _
  let a := fun z => basis (torsionProjection N (f.comp φ) (β.symm z))
  have ha : Function.Injective a := by
    intro x y h
    exact β.symm.injective (Subtype.ext (inj (hf (congrArg Subtype.val (basis.injective h)))))
  have hs := Finite.surjective_of_injective ha
  have ex (p : killedBy N (W.baseChange F).Point) : ∃ u : killedBy N (M.A.pointsOver F), φ u.val = p.val := by
    obtain ⟨z,hz⟩ := hs (basis (torsionProjection N f p))
    exact ⟨β.symm z,hf (congrArg Subtype.val (basis.injective hz))⟩
  exact Classical.axiomOfChoice ex

#print axioms manyPairVectorModel_eq
#print axioms manyPairVectorModel_act
#print axioms manyPairVectorModel_lift
end
end Q484.JointCrystal


