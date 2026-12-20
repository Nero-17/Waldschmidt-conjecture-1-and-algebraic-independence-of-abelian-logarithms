import Q484.Katz.Entry77GridAssembleFull
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {L M : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field M] [NumberField M] [Algebra L M]
    [Algebra M ℂ] [IsScalarTower L M ℂ] [DecidableEq M] {n : ℕ} [NeZero n]
    {E : WeierstrassCurve L} (a : Entry77GridReadout L M E)
local notation "W" => markedShort (E.c₄/12) (E.c₆/216)
local notation "Uₙ" => killedBy n (a.M.A.pointsOver M)
theorem entry77GridRowActual
    (ha : Nat.card (killedBy n ((W).baseChange M).Point) = n^2)
    (compat : ∀ z x y h, a.aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum M) ∈ a.M.e ⁻¹ᵁ U L 2, pivotRatios a.M.e 2 z hy = ![x,y,1])
    (A : ℝ) (den k : ℕ)
    (arch : ∀ (β : Uₙ ≃+ ZMod n × ZMod n) (σ : M →+* ℂ) (u : Uₙ), a.aff u.val ≠ 0 →
      ‖σ (a.M.value (a.M.pure β u.val))‖ ≤ Real.exp (A*(1+Real.log n)) ∧
      ‖σ (gridAffineX W (a.aff u.val))‖ ≤ Real.exp (A*(1+Real.log n)) ∧
      ‖σ (gridAffineY W (a.aff u.val))‖ ≤ Real.exp (A*(1+Real.log n)))
    (integ : ∀ (β : Uₙ ≃+ ZMod n × ZMod n) (u : Uₙ), a.aff u.val ≠ 0 →
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*a.M.value (a.M.pure β u.val)) ∧
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*gridAffineX W (a.aff u.val)) ∧
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*gridAffineY W (a.aff u.val))) :
    Entry77GridRow a n A den k := by
  let τ := IsScalarTower.toAlgHom L M ℂ
  obtain ⟨basisV,lift⟩ := entry77GridSlopeLift a.M.E a.M.e a.M.s a.M.c _ a.data τ
    ((W).baseChange M) a.aff ha a.inj
  let p := AddEquiv.ofBijective (torsionProjection n (a.M.E.project (Over.mk (fieldSpecMap L M))))
    (markedTorsionBijective a.M.E a.M.e M n (NeZero.pos n))
  let β := (p.symm.trans basisV).trans (entry77GridPair n)
  let q := fun t => p (basisV.symm t)
  have nz (t) (ht : t ≠ 0) : a.aff (q t).val ≠ 0 := by
    intro h
    have he : p (basisV.symm t) = 0 := Subtype.ext (a.aff.injective (h.trans (map_zero a.aff).symm))
    exact ht (basisV.symm.injective ((p.injective (he.trans (map_zero p).symm)).trans (map_zero basisV.symm).symm))
  refine ⟨fun t => if t = 0 then 0 else a.M.value (a.M.pure β (q t).val),
    fun t => if t = 0 then 0 else gridAffineX W (a.aff (q t).val),
    fun t => if t = 0 then 0 else gridAffineY W (a.aff (q t).val),?_,?_,?_⟩
  · intro t ht
    simp only [if_neg ht]
    let v : ℤ × ℤ := ((t 0).val,(t 1).val)
    have he : ![(v.1 : ZMod n),(v.2 : ZMod n)] = t := by
      funext j
      fin_cases j <;> simp [v]
    have hv := lift v
    rw [he] at hv
    have hp := (map_ne_zero_iff _ basisV.symm.injective).mpr ht
    obtain ⟨_,_,h₀,h₁,g₀,g₁,_⟩ := entry77GridPeriod a.data a.orient a.wp a.hz
    rw [entry77GridDivided a.frame a.data.Λ h₀ h₁ t,
      entry77GridDividedOne a.frame a.data.quasi g₀ g₁ t]
    have spec := chosenTowerCoord_spec a.M.E a.M.e a.M.s a.M.c _ a.data τ a.M.k
      a.deg a.M.hc a.M.hs (basisV.symm t) ((n:ℚ)⁻¹ • a.data.Λ v) ((n:ℚ)⁻¹ • a.data.quasi v) hp hv.symm
    have read : chosenTowerCoord a.M.E a.M.e a.M.s a.M.c a.M.k (basisV.symm t) =
        ![a.M.value (a.M.pure β (q t).val),gridAffineX W (a.aff (q t).val),
          gridAffineY W (a.aff (q t).val)] := by
      rw [manyPairVectorModel_eq a.M β (q t)]
      unfold manyPairVector
      rw [chartLift_eq a.M.E a.M.e a.M.s (NeZero.ne n) (q t).val (basisV.symm t).val rfl (basisV.symm t).property]
      cases eq : a.aff (q t).val with
      | zero => exact (nz t ht eq).elim
      | some x y h =>
        obtain ⟨hm,hr⟩ := compat (q t).val x y h eq
        change (a.M.E.project (Over.mk (fieldSpecMap L M)) (basisV.symm t).val).toMul.left (⊥ : PrimeSpectrum M) ∈ a.M.e ⁻¹ᵁ U L 2 at hm
        change pivotRatios a.M.e 2 (a.M.E.project (Over.mk (fieldSpecMap L M)) (basisV.symm t).val) hm = ![x,y,1] at hr
        unfold chosenTowerCoord
        dsimp only
        rw [dite_eq_left hm,hr,dite_eq_left hm]
        rfl
    have hs := spec.2
    rw [read] at hs
    exact ⟨hs 0,hs 1,hs 2,spec.1⟩
  · intro σ t
    by_cases ht : t = 0
    · simp only [if_pos ht,map_zero,norm_zero]
      exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le,(Real.exp_pos _).le⟩
    · simp only [if_neg ht]
      exact arch β σ (q t) (nz t ht)
  · intro t
    by_cases ht : t = 0
    · simp only [if_pos ht,mul_zero]
      exact ⟨isIntegral_zero,isIntegral_zero,isIntegral_zero⟩
    · simp only [if_neg ht]
      exact integ β (q t) (nz t ht)
#print axioms entry77GridRowActual
end
end Q484.Katz
