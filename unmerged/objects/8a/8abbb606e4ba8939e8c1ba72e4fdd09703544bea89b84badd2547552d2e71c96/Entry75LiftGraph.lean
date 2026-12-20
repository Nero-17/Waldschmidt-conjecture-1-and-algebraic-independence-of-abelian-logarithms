import Q484.JointCrystal.Entry75LiftMap
import Q484.CrystalFull.LiftGraph
import Q484.Crystal.InfPoints

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine Filter MvPolynomial
set_option maxHeartbeats 2800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L] [CharZero L]

theorem entry75LiftGraph (W₀ : WeierstrassCurve.Affine K) [((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (reference : CurvePresentation W₀ L) (E : WeierstrassCurve L) [E.IsElliptic]
    (href : W₀.map (algebraMap K L) = E)
    (α : AddMonoid.End E.toAffine.Point)
    (f : AddMonoid.End (Point ((W₀.baseChange L).baseChange ℂ)))
    (T : Bool × Bool → MvPolynomial Bool L) (ha : represents E T α)
    (hf : represents ((W₀.baseChange L).baseChange ℂ) (MvPolynomial.map (algebraMap L ℂ) ∘ T) f)
    (coords : ∀ x : E.toAffine.Point, x ≠ 0 →
      affineCoords ((W₀.baseChange L).baseChange ℂ) (entry75LiftMap W₀ reference E href x) =
        (algebraMap L ℂ) ∘ affineCoords E.toAffine x) :
    ∀ x, f (entry75LiftMap W₀ reference E href x) = entry75LiftMap W₀ reference E href (α x) := by
  let m := entry75LiftMap W₀ reference E href
  have inj : Function.Injective m := entry75LiftMap_injective W₀ reference E href
  letI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  have ev (z : Bool → L) (P : MvPolynomial Bool L) :
      algebraMap L ℂ (eval z P) = eval ((algebraMap L ℂ) ∘ z) (MvPolynomial.map (algebraMap L ℂ) P) := by
    rw [eval_map,← eval₂_comp]
  have eq : ∀ᶠ x in cofinite, f (m x) = m (α x) := by
    unfold represents at ha hf
    filter_upwards [ha, inj.tendsto_cofinite.eventually hf] with x hx hy
    have hn : m (α x) ≠ 0 := fun h => hx.2.2.1 (inj (h.trans (map_zero m).symm))
    apply affineCoords_inj _ hy.2.2.1 hn
    apply _root_.funext
    intro j
    have h1 := coords x hx.1
    have h2 := coords (α x) hx.2.2.1
    dsimp only [m] at *
    rw [hy.2.2.2 j,h1,h2,Function.comp_apply,hx.2.2.2 j,map_div₀,ev,ev]
    rfl
  intro x
  have shift : ∀ᶠ y in cofinite, f (m (x+y)) = m (α (x+y)) :=
    (show Function.Injective (fun y => x + y) from fun _ _ h => add_left_cancel h).tendsto_cofinite.eventually eq
  obtain ⟨y,hy,hxy⟩ := (eq.and shift).exists
  rw [map_add,map_add,map_add,map_add,hy] at hxy
  exact add_right_cancel hxy

#print axioms entry75LiftGraph
end Q484.JointCrystal
