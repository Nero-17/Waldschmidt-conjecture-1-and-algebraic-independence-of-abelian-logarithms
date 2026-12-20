import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
open Q484.HeightFull Q484.AddSection Q484.AddGraph
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {S K F G : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (M : Option S → ManyNodeVectorModel K) (W : Option S → WeierstrassCurve.Affine K)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : G → ManyNodePoints W F N)

def manyPairVectorFamily (y : G) (a : Option S × Fin 2) : F :=
  (M a.1).value ((M a.1).pure (β a.1) (q a.1 (P y a.1 a.2)).val)

include inj hq in
theorem manyPairVectorFamily_act
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := W i) g.toAlgHom (φ i y))
    (π : (F ≃ₐ[K] F) → Equiv.Perm G)
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j)) :
    ∀ (g : F ≃ₐ[K] F) y a, g (manyPairVectorFamily M W β q P y a) = manyPairVectorFamily M W β q P (π g y) a := by
  intro g y a
  apply manyPairVectorModel_act (M a.1) (W a.1) (β a.1) (φ a.1) (inj a.1) (he a.1) g
    (q a.1 (P y a.1 a.2)) (q a.1 (P (π g y) a.1 a.2))
  rw [hq,hq,hp]
  rfl

#print axioms manyPairVectorFamily_act
end
end Q484.JointCrystal


