import Q484.Crystal.ExceptionNeroRealizationSourceTower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourceLevelSequence {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (B : Finset ℕ) (d : ℕ)
    (level : ∀ n : ℕ, 0 < n → ∃ F : IntermediateField K L, ∃ _nf : NumberField F,
      FiniteDimensional K F ∧ ∃ _norm : Normal K F,
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal F = 1 →
          ∀ a, ∀ x : killedBy n (Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
          divisionBoundConstant K B * (n : ℝ) ^ (d + 1) ∧
        (∀ t : Lˣ, t ^ n = 1 → ∃ u : Fˣ, Units.map (algebraMap F L).toMonoidHom u = t))
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1) :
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
  have hn : ∀ᶠ r in atTop, 0 < m r ^ k :=
    (scale.m_top.eventually (eventually_gt_atTop 0)).mono fun _ hr => pow_pos hr _
  choose F nf fin norm hQ using fun r : ℕ => level (max (m r ^ k) 1) (by omega)
  letI : ∀ r, NumberField (F r) := nf
  letI : ∀ r, Normal K (F r) := norm
  obtain ⟨i,hi,hc⟩ := orientedCost scale k d B F imag himag (by
    filter_upwards [hn] with r hr
    have h := (hQ r).2
    rwa [max_eq_left hr] at h)
  refine ⟨F,nf,fin,norm,i,hi,?_⟩
  filter_upwards [hn,hc] with r hr hcost
  have hq := (hQ r).1
  rw [max_eq_left hr] at hq
  obtain ⟨cost,emb,hemb,hor,hζ⟩ := hcost
  let τ : F r →ₐ[K] ℂ := {
    toRingHom := emb.toRingHom
    commutes' := fun x => (hemb (algebraMap K (F r) x)).trans
      (IsScalarTower.algebraMap_apply K L ℂ x).symm }
  exact ⟨hr.ne',hq,cost,τ,hemb,hor,hζ⟩

#print axioms sourceLevelSequence
end Q484.Crystal.NeroFirstCopy
