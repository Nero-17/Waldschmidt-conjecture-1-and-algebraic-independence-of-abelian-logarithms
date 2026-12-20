import Q484.JointCrystal.ManyPairVectorFamily
import Q484.JointCrystal.ManyPairGridAll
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

open Q484.Height.MarkedProjection Q484.Quant
include inj hq in
theorem manyPairVectorGrid [IsScalarTower ℚ K F] [Algebra F ℂ] {d : ℕ}
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := W i) g.toAlgHom (φ i y))
    (π : (F ≃ₐ[K] F) → Equiv.Perm G)
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (A : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (C : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (u : ∀ i : Option S × Fin 2, ℂ →+ (((W i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ h, u i t = Point.some ((C i).X t) ((C i).Y t / 2) h)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    (grid : G → Fin d → ℝ) :
    let B := manyPairVectorFamily M W β q P
    let p := fun y j => (grid y j : ℂ)
    (∀ y, manyPairValid P y → A.x (p y) = 0) →
    (∀ y, manyPairValid P y → ∀ i, algebraMap F ℂ (B y i) = A.t i (p y) - (C i).ζ (A.z i (p y))) →
    (∀ y, manyPairValid P y → ∀ i, u i (A.z i (p y)) = complexPointEmbedding (W i.1) F (P y i.1 i.2).val) →
    (∀ y, manyPairValid P y → GridManyValues τ.toRingHom (manyPairValues P B y) A C (p y)) ∧
    (∀ g y, manyPairValid P y → GridManyValues (orbitEmbedding τ g).toRingHom
      (manyPairValues P B y) A C (p (π g y))) := by
  intro B p hx hb hu
  have hv (y) (hy : manyPairValid P y) : GridManyValues τ.toRingHom (manyPairValues P B y) A C (p y) := by
    rw [hτ]
    exact manyPairGridAt P B A C u aff zeroes y hy (p y) (hx y hy) (hb y hy) (hu y hy)
  exact ⟨hv,manyPairGridAll P B τ A C π grid hp
    (fun g y _ => manyPairVectorFamily_act M W β φ inj q hq P he π hp g y) hv⟩

#print axioms manyPairVectorGrid
end
end Q484.JointCrystal
