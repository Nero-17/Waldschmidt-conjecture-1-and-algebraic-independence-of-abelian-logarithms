import Q484.JointCrystal.ManyPairVectorGrid
import Q484.JointCrystal.ManyPairSecond
import Q484.JointCrystal.ManyPairPeriod
import Q484.JointCrystal.ManyPairGridRows
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
open Q484.HeightFull Q484.AddSection Q484.AddGraph
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {S K F : Type} [Fintype S] [DecidableEq S] {d : ℕ} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (M : Option S → ManyNodeVectorModel K) (W : Option S → WeierstrassCurve.Affine K)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : (Fin d → ZMod N) → ManyNodePoints W F N)

open Q484.Height.MarkedProjection Q484.Quant
include inj hq in
theorem manyPairPeriodGrid [IsScalarTower ℚ K F] [Algebra F ℂ]
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := W i) g.toAlgHom (φ i y))
    (π : (F ≃ₐ[K] F) → Equiv.Perm (Fin d → ZMod N))
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (U : Q484.CrystalFull.Frame ℂ) (V : S → Q484.CrystalFull.Frame ℂ)
    (C : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (u : ∀ i : Option S × Fin 2, ℂ →+ (((W i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ h, u i t = Point.some ((C i).X t) ((C i).Y t / 2) h)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (D : ∀ i, CurveBetti (W i) L)
    (hP : ∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom K F L) (P y i j).val =
        (manyNodeDecode D N (y ∘ h.symm) i j).val)
    (hu : ∀ i z, u i z = bettiPointCast (bettiComplexEq (W i.1) F L) ((D i.1).exp z))
    (quasi : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U V)⁻¹ 0 r =
      (D i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hquasi : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U V)⁻¹ 1 r =
      quasi i (if r = 0 then (1,0) else (0,1)))
    {T : Option S × Fin 2 → Type} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, ℂ × ℂ →+ T i)
    (sectionV : ∀ i, (((W i.1).baseChange F).baseChange ℂ).Point → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i a, expV i (0,a) = 0 → a = 0)
    (chart : ∀ i a b, u i a ≠ 0 → expV i (a,b + (C i).ζ a) = sectionV i (u i a) + inc i b)
    (period : ∀ i v, expV i ((D i.1).Λ v,quasi i v) = 0)
    (readV : ∀ i : Option S × Fin 2, ∀ y : killedBy N ((M i.1).A.pointsOver F), y.val ≠ 0 →
      N • (sectionV i (complexPointEmbedding (W i.1) F (φ i.1 y.val)) +
        inc i (algebraMap F ℂ ((M i.1).value ((M i.1).pure (β i.1) y.val)))) = 0) :
    let A := manyPairForms h U V
    let B := manyPairVectorFamily M W β q P
    let p := fun y j => (gridPoint (torsionEquiv d N y) j : ℂ)
    (∀ y, manyPairValid P y → GridManyValues τ.toRingHom (manyPairValues P B y) A C (p y)) ∧
    (∀ g y, manyPairValid P y → GridManyValues (orbitEmbedding τ g).toRingHom
      (manyPairValues P B y) A C (p (π g y))) := by
  intro A B p
  have rows := manyPairGridRows (N:=N) h U V (fun i => (D i.1).Λ) quasi hΛ hquasi
  have eq (y) (i : Option S × Fin 2) : u i (A.z i (p y)) =
      complexPointEmbedding (W i.1) F (P y i.1 i.2).val := by
    rw [hu,show A.z i (p y) = (D i.1).Λ (manyPairLatticeIndex h y i) / N from (rows y i).1]
    exact manyPairLatticePeriod h D P hP y i
  refine manyPairVectorGrid M W β φ inj q hq P he π hp τ hτ A C u aff zeroes
    (fun y => gridPoint (torsionEquiv d N y)) (fun _ _ => rfl) ?_ (fun y _ => eq y)
  intro y hy i
  exact manyPairSecond (M i.1) (W i.1) (β i.1) (φ i.1) (u i) (C i).ζ (expV i)
    (sectionV i) (inc i) (vertical i) (chart i) (readV i) (P y i.1 i.2) (hy i.1 i.2)
    (q i.1 (P y i.1 i.2)) (hq i.1 _) _ _ _ _ (period i (manyPairLatticeIndex h y i))
    (rows y i).1 (rows y i).2 (eq y i)

#print axioms manyPairPeriodGrid
end
end Q484.JointCrystal


