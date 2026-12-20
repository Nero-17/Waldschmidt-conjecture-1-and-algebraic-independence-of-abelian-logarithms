import Q484.JointCrystal.ManyPairClassicalSecond
import Q484.JointCrystal.ManyPairVectorGrid
import Q484.JointCrystal.ManyPairSecond
import Q484.JointCrystal.ManyPairPeriod
import Q484.JointCrystal.ManyPairGridRows
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
open Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
attribute [local instance] sectionAlgebra weierstrassAction
set_option Elab.async false
set_option pp.universes false
set_option quotPrecheck false
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {S K F : Type} [Fintype S] [DecidableEq S] {d : ℕ} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [decF : DecidableEq F] {N : ℕ} [NeZero N]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)

variable
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point (((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy N (((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : (Fin d → ZMod N) → ManyNodePoints (fun a : Option S => markedShort (g₂ a) (g₃ a)) F N)

open Q484.Height.MarkedProjection Q484.Quant
include inj hq in
theorem manyPairClassicalGrid [IsScalarTower ℚ K F] [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ]
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (g₂ a) (g₃ a)) i) g.toAlgHom (φ i y))
    (π : (F ≃ₐ[K] F) → Equiv.Perm (Fin d → ZMod N))
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (U : Q484.CrystalFull.Frame ℂ) (V : S → Q484.CrystalFull.Frame ℂ)
    (C : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (u : ∀ i : Option S × Fin 2, ℂ →+ ((((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ h, u i t = Point.some ((C i).X t) ((C i).Y t / 2) h)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (D : ∀ i, CurveBetti ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i) L)
    (hP : ∀ y i j, Point.map (W' := (fun a : Option S => markedShort (g₂ a) (g₃ a)) i) (IsScalarTower.toAlgHom K F L) (P y i j).val =
        (manyNodeDecode D N (y ∘ h.symm) i j).val)
    (hu : ∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1) F L) ((D i.1).exp z))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (M i).E.degree = 1)
    (ρ : ∀ i, (M i).A.pointsOver ℂ ≃+ Point ((((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F).baseChange ℂ))
    (hcast : ∀ i y, ρ i (restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i) F (φ i y))
    (hproj : ∀ (i : Option S × Fin 2) z, ρ i.1 ((R i.1).projC z) = u i z)
    (hζ : ∀ i, (C i).ζ = (R i.1).ζ)
    (hper : ∀ i, (D i).Λ = (R i).Λ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U V)⁻¹ 0 r =
      (D i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U V)⁻¹ 1 r =
      (R i.1).quasi (if r = 0 then (1,0) else (0,1))) :
    let A := manyPairForms h U V
    let B := manyPairVectorFamily M (fun a : Option S => markedShort (g₂ a) (g₃ a)) β q P
    let p := fun y j => (gridPoint (torsionEquiv d N y) j : ℂ)
    (∀ y, manyPairValid P y → GridManyValues τ.toRingHom (manyPairValues P B y) A C (p y)) ∧
    (∀ g y, manyPairValid P y → GridManyValues (orbitEmbedding τ g).toRingHom
      (manyPairValues P B y) A C (p (π g y))) := by
  have hdec : decF = (fun a b : F => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst decF
  intro A B p
  have rows := manyPairGridRows (N:=N) h U V (fun i => (D i.1).Λ) (fun i => (R i.1).quasi) hΛ hη
  have eq (y) (i : Option S × Fin 2) : u i (A.z i (p y)) =
      complexPointEmbedding ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1) F (P y i.1 i.2).val := by
    rw [hu,show A.z i (p y) = (D i.1).Λ (manyPairLatticeIndex h y i) / N from (rows y i).1]
    exact manyPairLatticePeriod h D P hP y i
  refine manyPairVectorGrid M (fun a : Option S => markedShort (g₂ a) (g₃ a)) β φ inj q hq P he π hp τ hτ A C u aff zeroes
    (fun y => gridPoint (torsionEquiv d N y)) (fun _ _ => rfl) ?_ (fun y _ => eq y)
  intro y hy i
  have hy' : (q i.1 (P y i.1 i.2)).val ≠ 0 := by
    intro e
    exact hy i.1 i.2 ((hq i.1 _).symm.trans (by rw [e,map_zero]))
  rw [hζ]
  refine (M i.1).manyPairClassicalSecond (R i.1) (g₃ i.1) (φ i.1) (inj i.1) (compat i.1)
    (deg i.1) (ρ i.1) (hcast i.1) (β i.1) (q i.1 (P y i.1 i.2)) hy'
    (manyPairLatticeIndex h y i) _ _ ?_ (rows y i).2 ?_
  · rw [← hper]
    exact (rows y i).1
  · rw [hq,hproj]
    exact eq y i

#print axioms manyPairClassicalGrid
end
end Q484.JointCrystal




