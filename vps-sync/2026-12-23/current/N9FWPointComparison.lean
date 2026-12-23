import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
noncomputable section
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

def fwRepresentedCoordinates (T : Over (Spec (.of L)))
    (x : T ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)) :
    Fin k → (Over.mk (T.hom ≫ s) ⟶ A.variety) :=
  fun i => (Over.homMk (x.left ≫ pullback.fst (incidencePower (Fin k) A.variety).hom s)
    (V := incidencePower (Fin k) A.variety) (U := Over.mk (T.hom ≫ s)) (by
      have h : x.left ≫ pullback.snd (incidencePower (Fin k) A.variety).hom s = T.hom :=
        Over.w x
      rw [Category.assoc, pullback.condition, ← Category.assoc, h]
      rfl)) ≫ Pi.π (fun _ : Fin k => A.variety) i

theorem fwRepresentedPointComparison
    [GrpObj (Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s))]
    [IsCommMonObj (Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s))]
    (rep : ∀ T : Over (Spec (.of L)),
      Function.Bijective (fwRepresentedCoordinates A s k T) ∧
      fwRepresentedCoordinates A s k T 1 = 1 ∧
      (∀ x y, fwRepresentedCoordinates A s k T (x*y) =
        fwRepresentedCoordinates A s k T x * fwRepresentedCoordinates A s k T y) ∧
      ∀ x, fwRepresentedCoordinates A s k T x⁻¹ =
        (fwRepresentedCoordinates A s k T x)⁻¹) :
    let e := (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)
    e 1 = 1 ∧ (∀ x y, e (x*y) = e x * e y) ∧ (∀ x, e x⁻¹ = (e x)⁻¹) ∧
    (∀ x (N : ℕ), e (x^N) = (e x)^N) ∧
    ∀ (N : ℕ) u, (fwPointEquiv A s k u)^N =
      fwPointEquiv A s k (fwProductPow A s k N u) := by
  let e := (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)
  let b : Over.mk s ⟶ Over.mk ((fieldSource L).hom ≫ s) :=
    Over.homMk (𝟙 _) (by change 𝟙 _ ≫ (𝟙 _ ≫ s) = s; simp)
  have identify (x : fieldSource L ⟶ Over.mk
      (pullback.snd (incidencePower (Fin k) A.variety).hom s)) (i : Fin k) :
      e x i = b ≫ fwRepresentedCoordinates A s k (fieldSource L) x i := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp (fwRepresentedCoordinates A s k (fieldSource L) x i).left).symm
  have mul : ∀ x y, e (x*y) = e x * e y := by
    intro x y
    funext i
    rw [Pi.mul_apply, identify, identify, identify,
      (rep (fieldSource L)).2.2.1 x y, Pi.mul_apply, MonObj.comp_mul]
  let m : (fieldSource L ⟶ Over.mk
      (pullback.snd (incidencePower (Fin k) A.variety).hom s)) ≃*
      (Fin k → (Over.mk s ⟶ A.variety)) := { toEquiv := e, map_mul' := mul }
  refine ⟨map_one m, mul, fun x => map_inv m x, fun x N => map_pow m x N, ?_⟩
  intro N u
  apply m.injective
  rw [map_pow]
  change e (fwPointEquiv A s k u) ^ N = e (fwPointEquiv A s k (fwProductPow A s k N u))
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, fwProductPow,
    Equiv.apply_symm_apply] <;> rfl
end
end Q484.Local
