import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.HeightComplex.RankArchDiskCoord
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.Height.SigmaPeriods Q484.JointCrystal Q484.Geometry
open CategoryTheory AlgebraicGeometry Q484.Local Q484.AddSection
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

theorem rawWindowRigid {F K : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (M : ManyNodeVectorModel K) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K) (E : WeierstrassCurve.Affine F)
    [E.IsElliptic] [(W.baseChange F).IsElliptic]
    (h1 : (W.baseChange F).a₁ = 0) (h2 : (W.baseChange F).a₂ = 0)
    (h3 : (W.baseChange F).a₃ = 0) (h4 : (W.baseChange F).a₄ = -E.c₄/48)
    (h6 : (W.baseChange F).a₆ = -E.c₆/864)
    (φ : M.A.pointsOver F ≃+ (W.baseChange F).Point)
    (b : (W.baseChange F).Point → F)
    (law : JetModelSlopeLaw (W.baseChange F) E
      (centerRestrict N (gridModelEquiv E (W.baseChange F) h1 h2 h3 h4 h6)) b)
    (hs : ∀ P Q : killedBy N (M.A.pointsOver F), P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 →
      gridAffineX W (φ P.val) ≠ gridAffineX W (φ Q.val) →
      M.value (M.pure β P.val) + M.value (M.pure β Q.val) - M.value (M.pure β (P+Q).val) =
      (gridAffineY W (φ P.val) - gridAffineY W (φ Q.val)) /
        (2 * (gridAffineX W (φ P.val) - gridAffineX W (φ Q.val))))
    (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) :
    ![M.value (M.pure β P.val),gridAffineX W (φ P.val),gridAffineY W (φ P.val)] =
      psiManyCoord (W.baseChange F) E
        (centerRestrict N (gridModelEquiv E (W.baseChange F) h1 h2 h3 h4 h6)) b (φ P.val) := by
  let π := centerRestrict N φ
  let D := W.baseChange F
  let f := centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)
  let coord := fun Q : killedBy N (M.A.pointsOver F) => if Q = 0 then (0 : Fin 3 → F) else
    ![M.value (M.pure β Q.val),gridAffineX W (φ Q.val),gridAffineY W (φ Q.val)]
  have card : Nat.card (killedBy N D.Point) = N^2 := by
    rw [Nat.card_congr (π.symm.trans β).toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  have hxy (Q : killedBy N (M.A.pointsOver F)) (hq : Q ≠ 0) :
      let T := (π Q).val
      let x := affineCoords E (jetLabelPoint f T) false
      let y := affineCoords E (jetLabelPoint f T) true
      coord Q 1 = x + E.b₂/12 ∧ coord Q 2 = 2*y+E.a₁*x+E.a₃ := by
    intro T x y
    have hn : T ≠ 0 := fun h => (map_ne_zero_iff _ π.injective).mpr hq (Subtype.ext h)
    have hv : jetLabelPoint f T = (gridModelEquiv E D h1 h2 h3 h4 h6).symm T :=
      jetLabelPoint_val f T (π Q).property
    simp only [coord,if_neg hq,Matrix.cons_val_one,Matrix.cons_val_two]
    change gridAffineX W T = affineCoords E (jetLabelPoint f T) false + E.b₂/12 ∧
      gridAffineY W T = 2*affineCoords E (jetLabelPoint f T) true +
        E.a₁*affineCoords E (jetLabelPoint f T) false+E.a₃
    rw [hv]
    cases ht : T with
    | zero => exact (hn ht).elim
    | some u v h =>
      change u = (u-E.b₂/12)+E.b₂/12 ∧
        2*v = 2*(v-(E.a₁*(u-E.b₂/12)+E.a₃)/2)+E.a₁*(u-E.b₂/12)+E.a₃
      constructor <;> ring
  have result := chosenTowerCoordRigid D E f π coord card b law (by simp [coord]) hxy
    (by
      intro A B ha hb hab
      simp only [coord,if_neg ha,if_neg hb,if_neg hab]
      exact hs A B ha hb hab) P
  rw [show coord P = _ from if_neg hp] at result
  exact result
#print axioms rawWindowRigid
end Q484.Signed.Direct

