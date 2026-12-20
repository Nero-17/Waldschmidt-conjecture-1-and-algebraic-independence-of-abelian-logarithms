import Q484.Crystal.ExceptionNeroRealizationSourceTower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourceTower {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (incl : ∀ a, Point ((W a).baseChange L) →+ fieldRows A.variety L)
    (inj : ∀ a, Function.Injective (incl a))
    (eqv : ∀ a (gal : L ≃ₐ[K] L) x, incl a (gal • x) = gal • incl a x)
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
  intro d
  have hn : ∀ᶠ r in atTop, 0 < m r ^ k :=
    (scale.m_top.eventually (eventually_gt_atTop 0)).mono fun _ hr => pow_pos hr _
  obtain ⟨B,_,F,nf,fin,norm,Q,hQ⟩ :=
    bounded_division_sequence L E R milne S hS hgood hFW expE onto ker _ hn
  letI : ∀ r, NumberField (F r) := nf
  letI : ∀ r, Normal K (F r) := norm
  obtain ⟨i,hi,hc⟩ := orientedCost scale k d B F imag himag
    (hQ.mono fun r hr => ⟨hr.2.2.1,hr.2.2.2.2.2⟩)
  refine ⟨F,nf,fin,norm,i,hi,?_⟩
  filter_upwards [hn,hQ,hc] with r hr hq hcost
  obtain ⟨cost,emb,hemb,hor,hζ⟩ := hcost
  let τ : F r →ₐ[K] ℂ := {
    toRingHom := emb.toRingHom
    commutes' := fun x => (hemb (algebraMap K (F r) x)).trans
      (IsScalarTower.algebraMap_apply K L ℂ x).symm }
  exact ⟨hr.ne',sourceTowerFixed E incl inj eqv (F r) hr hq.2.2.2.2.1,
    cost,τ,hemb,hor,hζ⟩

end Q484.Crystal.NeroFirstCopy

