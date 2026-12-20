import Q484.Crystal.ExceptionNeroRealizationSourceChart
import Q484.Crystal.ExceptionNeroRealizationSourceFanTower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open CategoryTheory.Limits
open Q484.Curve WeierstrassCurve.Projective
attribute [local instance] chartElliptic
theorem sourceChartTower {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (Y : I × Fin 4 → AbelianVariety K)
    (pr : ∀ a, A.variety ⟶ (Y a).variety) [∀ a, IsMonHom (pr a)]
    (lim : IsLimit (Fan.mk A.variety pr))
    [∀ a, (W a).IsElliptic]
    (rep : ∀ a, fieldRows (Y a).variety L → ellipticTriple ((W a).baseChange L).toProjective)
    (repC : ∀ a, fieldRows (Y a).variety ℂ → ellipticTriple ((W a).baseChange ℂ).toProjective)
    (separate : ∀ a x y, (rep a x).val ≈ (rep a y).val → x = y)
    (exhaust : ∀ a (P : ellipticTriple ((W a).baseChange L).toProjective),
      ∃ x, (rep a x).val ≈ P.val)
    (plus : ∀ a x y, (rep a (x+y)).val ≈
      ((W a).baseChange L).toProjective.add (rep a x).val (rep a y).val)
    (base : ∀ a (φ : L →ₐ[K] ℂ) x,
      (repC a (restrictPoints (Y a).variety (receivingArrow φ) x)).val ≈ φ ∘ (rep a x).val)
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
          ∀ a, ∀ x : killedBy (m r ^ k) (WeierstrassCurve.Affine.Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(d+1)+1) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1 := by
  exact sourceFanTower (W := W) E Y pr lim
    (fun a => sourceChartCoord ((W a).baseChange L).toProjective (rep a)
      (separate a) (exhaust a) (plus a))
    (fun a x => tripleToAffine ((W a).baseChange ℂ).toProjective (repC a x))
    (fun a => sourceChart (W a) (Y a) (rep a) (repC a) (separate a)
      (exhaust a) (plus a) (base a))
    R milne S hS hgood hFW expE onto ker scale k imag himag

#print axioms sourceChartTower
end Q484.Crystal.NeroFirstCopy

