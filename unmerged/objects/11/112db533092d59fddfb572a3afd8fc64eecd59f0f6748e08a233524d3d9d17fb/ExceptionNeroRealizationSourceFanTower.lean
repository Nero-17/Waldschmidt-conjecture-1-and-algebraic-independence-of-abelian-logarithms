import Q484.Crystal.ExceptionNeroRealizationSourceComplex
import Q484.Crystal.ExceptionNeroRealizationSourceFan
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open CategoryTheory.Limits
theorem sourceFanTower {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (Y : I × Fin 4 → AbelianVariety K)
    (pr : ∀ a, A.variety ⟶ (Y a).variety) [∀ a, IsMonHom (pr a)]
    (lim : IsLimit (Fan.mk A.variety pr))
    (coord : ∀ a, fieldRows (Y a).variety L ≃+ Point ((W a).baseChange L))
    (readC : ∀ a, fieldRows (Y a).variety ℂ → Point ((W a).baseChange ℂ))
    (chart : ∀ a (emb : L →ₐ[K] ℂ) x,
      readC a (restrictPoints (Y a).variety (receivingArrow emb) x) =
        Point.map (W' := W a) emb (coord a x))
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
  apply sourceComplexTower E (sourceFanEquiv Y pr lim W coord)
    (fun x a => readC a (mapFieldPoints (pr a) x)) _
    R milne S hS hgood hFW expE onto ker scale k imag himag
  intro emb x a
  have h : mapFieldPoints (pr a) (restrictPoints A.variety (receivingArrow emb) x) =
      restrictPoints (Y a).variety (receivingArrow emb) (mapFieldPoints (pr a) x) :=
    congrArg Additive.ofMul (Category.assoc (receivingArrow emb) x.toMul (pr a))
  rw [h]
  exact chart a emb (mapFieldPoints (pr a) x)

end Q484.Crystal.NeroFirstCopy
