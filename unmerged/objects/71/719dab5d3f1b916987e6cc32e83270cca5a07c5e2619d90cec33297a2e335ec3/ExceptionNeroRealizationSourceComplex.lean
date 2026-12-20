import Q484.Crystal.ExceptionNeroRealizationSourceProduct
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourceComplexTower {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (f : fieldRows A.variety L ≃+ (∀ a, Point ((W a).baseChange L)))
    (readC : fieldRows A.variety ℂ → ∀ a, Point ((W a).baseChange ℂ))
    (chart : ∀ (emb : L →ₐ[K] ℂ) x a,
      readC (restrictPoints A.variety (receivingArrow emb) x) a =
        Point.map (W' := W a) emb (f x a))
    (R : E.points) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R) S)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (expE : (X → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1) :
    let d := Fintype.card X ^ 2 + Fintype.card X + 1
    ∃ F : ℕ → IntermediateField K L, ∃ _nf : ∀ r, NumberField (F r),
      ∃ _fin : ∀ r, FiniteDimensional K (F r), ∃ _norm : ∀ r, Normal K (F r),
      ∃ i : K, i ^ 2 = -1 ∧ ∀ᶠ r in atTop,
        m r ^ k ≠ 0 ∧
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal (F r) = 1 →
          ∀ a, ∀ x : killedBy (m r ^ k) (Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(d+1)+1) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1 := by
  apply sourceProductTower E f _ R milne S hS hgood hFW expE onto ker scale k imag himag
  intro gal x a
  let emb := IsScalarTower.toAlgHom K L ℂ
  apply Point.map_injective (W' := W a) emb
  rw [← chart]
  have he : receivingArrow (emb.comp gal.toAlgHom) = receivingArrow emb ≫ galoisArrow gal := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (emb.comp gal.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom emb.toRingHom) ≫
        Spec.map (CommRingCat.ofHom gal.toRingEquiv.toRingHom)
    rw [← Spec.map_comp]
    rfl
  have hr : restrictPoints A.variety (receivingArrow emb) (gal • x) =
      restrictPoints A.variety (receivingArrow (emb.comp gal.toAlgHom)) x := by
    rw [he]
    exact congrArg Additive.ofMul (Category.assoc (receivingArrow emb) (galoisArrow gal) x.toMul).symm
  rw [hr, chart]
  generalize f x a = P
  cases P <;> rfl

end Q484.Crystal.NeroFirstCopy
