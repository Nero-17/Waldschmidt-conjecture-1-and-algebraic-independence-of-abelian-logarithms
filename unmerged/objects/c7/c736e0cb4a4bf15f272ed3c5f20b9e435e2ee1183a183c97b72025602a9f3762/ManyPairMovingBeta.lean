import Q484.SignedFull.DirectPsiOrbitDenPure
import Q484.HeightFull.ChosenTowerCoordRigid
import Q484.JointCrystal.ManyPairReceiveCoords
import Q484.JointCrystal.ManyPairGrid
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
theorem manyPairMovingBeta (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (data : MarkedArchClassical M.E M.e M.s M.c (W.c₄/12))
    (φ : M.A.pointsOver F →+ Point ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →+* L) (e : PowerSeries R →+* L)
    (D : WeierstrassCurve k) (E : WeierstrassCurve L)
    (v : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : killedBy N (M.A.pointsOver F) ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (B : D.toAffine.Point → L) (law : JetModelSlopeLaw D E v B)
    (hxy : ∀ Q : killedBy N (M.A.pointsOver F), Q ≠ 0 →
      let P := (entry75ShortBaseChange W F).symm (φ Q.val)
      let T := jetLabelPoint v (π Q).val
      σ (affineCoords (W.baseChange F) P false) = affineCoords E.toAffine T false ∧
      σ (affineCoords (W.baseChange F) P true) = affineCoords E.toAffine T true)
    (ha : σ (W.baseChange F).a₁ = E.a₁) (hc : σ (W.baseChange F).a₃ = E.a₃)
    (hd : σ (W.baseChange F).b₂ = E.b₂)
    (Q : killedBy N (M.A.pointsOver F)) (nq : φ Q.val ≠ 0)
    (a₁ b : PowerSeries R) (he : e a₁ = E.a₁) (hb : e b = B (π Q).val - E.a₁/2) :
    σ (M.value (M.pure β Q.val)) = e b + e a₁/2 := by
  let C := markedShort (W.c₄/12) (W.c₆/216)
  let coord := fun A : killedBy N (M.A.pointsOver F) => if A = 0 then (0 : Fin 3 → L) else
    ![σ (M.value (M.pure β A.val)),σ (gridAffineX C (φ A.val)),σ (gridAffineY C (φ A.val))]
  have nz (A : killedBy N (M.A.pointsOver F)) (h : A ≠ 0) : φ A.val ≠ 0 :=
    (map_ne_zero_iff φ inj).mpr (fun heq => h (Subtype.ext heq))
  have hq : Q ≠ 0 := fun h => nq (by rw [h,AddSubgroup.coe_zero,map_zero])
  have h := chosenTowerCoordRigid D E v π coord card B law (by simp [coord]) (by
    intro A hn
    have xy := hxy A hn
    dsimp only at xy ⊢
    simp only [coord,if_neg hn,Matrix.cons_val_one,Matrix.cons_val_two]
    rw [← xy.1,← xy.2,← ha,← hc,← hd]
    have n := nz A hn
    cases eq : φ A.val with
    | zero => exact (n eq).elim
    | some x y h =>
      obtain ⟨_,eq'⟩ := entry75ShortBaseChange_symm_some W F x y h
      rw [eq']
      simp only [gridAffineX,gridAffineY,affineCoords,Bool.false_eq_true,↓reduceIte,
        map_sub,map_mul,map_add,map_div₀,map_ofNat]
      constructor <;> simp <;> ring) (by
    intro A T na nt ns
    simp only [coord,if_neg na,if_neg nt,if_neg ns,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
    change σ (gridAffineX C (φ A.val)) ≠ σ (gridAffineX C (φ T.val)) →
      σ (M.value (M.pure β A.val)) + σ (M.value (M.pure β T.val)) -
        σ (M.value (M.pure β (A+T).val)) =
        (σ (gridAffineY C (φ A.val)) - σ (gridAffineY C (φ T.val))) /
          (2 * (σ (gridAffineX C (φ A.val)) - σ (gridAffineX C (φ T.val))))
    intro ne
    have eq := M.pureSlope data (W.c₆/216) φ inj compat deg τ β A T na nt ns
      (fun h => ne (congrArg σ h))
    have hm := congrArg σ eq
    rw [map_sub,map_add,map_div₀,map_sub,map_mul,map_ofNat,map_sub] at hm
    exact hm) Q
  have nn : (π Q).val ≠ 0 := fun h => (map_ne_zero_iff _ π.injective).mpr hq (Subtype.ext h)
  rw [hb,he,sub_add_cancel]
  simpa only [coord,if_neg hq,psiManyCoord,if_neg nn,Matrix.cons_val_zero] using congrFun h 0
#print axioms manyPairMovingBeta
end
end Q484.JointCrystal.ManyNodeVectorModel


