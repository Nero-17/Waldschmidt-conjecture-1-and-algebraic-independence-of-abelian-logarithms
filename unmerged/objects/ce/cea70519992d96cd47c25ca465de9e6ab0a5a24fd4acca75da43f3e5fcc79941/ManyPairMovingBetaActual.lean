import Q484.JointCrystal.ManyPairMovingBeta
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {K F L k R : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Field L] [CharZero L] [Field k] [DecidableEq k] [CommRing R]
    {N : ℕ} [NeZero N]
theorem manyPairMovingBetaActual [Algebra K L] (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (data : MarkedArchClassical M.E M.e M.s M.c (W.c₄/12))
    (φ : M.A.pointsOver F →+ Point ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L) (e : PowerSeries R →+* L)
    (D : WeierstrassCurve k)
    (v : killedBy N (W.baseChange L).Point ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (B : D.toAffine.Point → L) (law : JetModelSlopeLaw D (W.baseChange L) v B)
    (Q : killedBy N (M.A.pointsOver F)) (nq : φ Q.val ≠ 0)
    (a₁ b : PowerSeries R) (he : e a₁ = (W.baseChange L).a₁)
    (hb : e b = B (v (torsionProjection N (Point.map (W' := W) σ)
      (torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom
        (torsionProjection N φ Q)))).val - (W.baseChange L).a₁/2) :
    σ (M.value (M.pure β Q.val)) = e b + e a₁/2 := by
  let f := (Point.map (W' := W) σ).comp ((entry75ShortBaseChange W F).symm.toAddMonoidHom.comp φ)
  have hi : Function.Injective f := (Point.map_injective (W' := W) σ).comp
    ((entry75ShortBaseChange W F).symm.injective.comp inj)
  let u := v.toAddMonoidHom.comp (torsionProjection N f)
  letI := Fintype.ofEquiv _ β.symm.toEquiv
  have nc : Nat.card (killedBy N D.toAffine.Point) = N^2 := card
  haveI : Finite (killedBy N D.toAffine.Point) :=
    Nat.finite_of_card_ne_zero (by rw [nc]; exact pow_ne_zero _ (NeZero.ne N))
  letI := Fintype.ofFinite (killedBy N D.toAffine.Point)
  have bij : Function.Bijective u := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro a c h
      exact Subtype.ext (hi (congrArg Subtype.val (v.injective h)))
    · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,nc,
        Nat.card_congr β.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  let π := AddEquiv.ofBijective u bij
  have ha : σ (W.baseChange F).a₁ = (W.baseChange L).a₁ := σ.commutes W.a₁
  have hc : σ (W.baseChange F).a₃ = (W.baseChange L).a₃ := σ.commutes W.a₃
  have hd : σ (W.baseChange F).b₂ = (W.baseChange L).b₂ := by
    change σ (W.map (algebraMap K F)).b₂ = (W.map (algebraMap K L)).b₂
    rw [WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₂,σ.commutes]
  refine M.manyPairMovingBeta W data φ inj compat deg τ β σ.toRingHom e D (W.baseChange L)
    v π card B law ?_ ha hc hd Q nq a₁ b he hb
  intro A _
  dsimp only
  have eq : jetLabelPoint v (π A).val = f A.val := by
    rw [jetLabelPoint_val v _ (π A).property]
    exact congrArg Subtype.val (v.symm_apply_apply (torsionProjection N f A))
  rw [eq]
  unfold f
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  generalize (entry75ShortBaseChange W F).symm (φ A.val) = T
  cases T with
  | zero => exact ⟨map_zero σ,map_zero σ⟩
  | some x y h => exact ⟨rfl,rfl⟩
#print axioms manyPairMovingBetaActual
end
end Q484.JointCrystal.ManyNodeVectorModel
