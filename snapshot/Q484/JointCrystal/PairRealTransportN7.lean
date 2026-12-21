import Q484.JointCrystal.PairOrbitTransportN6
import Q484.JointCrystal.PairOrbitPermN7
import Q484.JointCrystal.ManyPairVectorFamily

namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
open Q484.HeightFull Q484.Mixed MvPolynomial Q484.Geometry WeierstrassCurve.Affine
open Q484.Arch Q484.Smooth Q484.Crystal Q484.Upper Q484.General Q484.Stopping
open Q484.AddSection Q484.AddGraph Q484.MovingCompare
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {S L F U : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] [DecidableEq F] {d N : ℕ} [NeZero N]
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)

theorem pairRealTransportN7
    (M : Option S → ManyNodeVectorModel L) (E : Option S → WeierstrassCurve.Affine L)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((E i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy N ((E i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (Q : (Fin d → ZMod N) → ManyNodePoints E F N)
    (he : ∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := E i) g.toAlgHom (φ i y))
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (hp : ∀ (g : F ≃ₐ[L] F) y i j,
      let R := manyNodeBoxMatrix N h (ρ g)
      Q (curveBoxTransport R.val R.isUnit y) i j = torsionTranslate N g (Q y i j))
    (g : F ≃ₐ[L] F)
    (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
    (polys : U → MvPolynomial (Unit × P Lab) L) (J : ℕ) :
    let B := manyPairVectorFamily M E β q Q
    let π := pairOrbitPermN7 (Equiv.refl (Fin d → ZMod N)) (manyNodeBoxMatrix N h (ρ g))
    let Z := fun u => productJet J (fun z => jetAtPoint (denom Lab) W polys
      (point (manyPairValid Q z) (manyPairValues Q B z)) u)
    ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J π) (productPerm d J π) := by
  intro B π Z u
  let perm := fun a : F ≃ₐ[L] F =>
    (curveBoxTransport (manyNodeBoxMatrix N h (ρ a)).val
      (manyNodeBoxMatrix N h (ρ a)).isUnit).toEquiv
  have equiv := manyPairVectorFamily_act M E β φ inj q hq Q he perm hp
  have eq : π = perm g := by ext y; rfl
  rw [eq]
  exact pairOrbitTransportN6 h ρ Q B g W polys u J (hp g) (fun y _ i => equiv g y i)

#print axioms pairRealTransportN7
end Q484.JointCrystal
