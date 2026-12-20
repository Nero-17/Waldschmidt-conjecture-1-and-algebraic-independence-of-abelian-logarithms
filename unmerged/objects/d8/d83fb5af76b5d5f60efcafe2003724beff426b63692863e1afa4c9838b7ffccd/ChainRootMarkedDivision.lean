import Q484.SingleCrystal.ChainRootSigmaInput
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine Q484.Height.ComplexFactor
open scoped Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
variable {K F L I E : Type} [LinearOrder I] [AddCommGroup E] [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Algebra L ℂ] [Algebra F ℂ]
  [IsScalarTower F L ℂ] [DecidableEq F] [DecidableEq L] (W : WeierstrassCurve.Affine K)
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
local notation "Pts" => schemePoints B (Over.mk (fieldSpecMap K F))

theorem chainRootMarkedDivision (d : CurveBetti W L) {N : ℕ} [NeZero N]
    (β : killedBy N Pts ≃+ ZMod N × ZMod N)
    (matchB : ∀ y, β y = d.basis N (NeZero.ne _) (torsionProjection N
      (b.toAddMonoidHom.comp (towerPoints K F L B)) y))
    (φ : Pts →+ Point (W.baseChange F))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
        b (towerPoints K F L B y))
    (u : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (hU : ∀ v, u (d.Λ v / N) = bettiPointCast (bettiComplexEq W F L) (d.exp (d.Λ v / N)))
    (exactness : ∀ x, u x = 0 ↔ ∃ v, d.Λ v = x) (onto : Function.Surjective u)
    (π : I → E →+ Pts) (P Q : E) (hQ : N • Q = P)
    (mark : ∀ i : I, upperMarks i → Pts)
    (m : ∀ i : I, upperMarks i → ℤ) (hmark : ∀ i j, mark i j = m i j • π j.val P)
    (q : ∀ i : I, upperMarks i → ℂ)
    (hp : ∀ i j, complexPointEmbedding W L (b (towerPoints K F L B (mark i j))) = d.exp (q i j))
    (hu : ∀ i j, u (q i j) = bettiPointCast (bettiComplexEq W F L) (d.exp (q i j))) :
    ∃ (w : ∀ i : I, upperMarks i → ℂ) (a : ∀ i : I, upperMarks i → Point (W.baseChange F)),
      (∀ i j, N • a i j = φ (mark i j)) ∧ (∀ i j, complexPointEmbedding W F (a i j) = u (w i j)) ∧
      ∀ i j, q i j = N • w i j := by
  have base (i : I) (j : upperMarks i) : complexPointEmbedding W F (φ (mark i j)) = u (q i j) := by
    rw [← bettiComplexPoint (L:=L),cast,hp,hu]
  choose z hz using fun (i : I) (j : upperMarks i) => onto (complexPointEmbedding W F (φ (m i j • π j.val Q)))
  have per (i : I) (j : upperMarks i) : ∃ v, d.Λ v = q i j - N • z i j := by
    apply (exactness _).mp
    rw [map_sub,map_nsmul,hz,← map_nsmul,← map_nsmul,smul_comm N (m i j),← map_nsmul,hQ,← hmark i j,base,sub_self]
  choose v hv using per
  let shift := fun i j => β.symm ((v i j).1,(v i j).2)
  refine ⟨fun i j => z i j + d.Λ (v i j) / N, fun i j => φ (m i j • π j.val Q + (shift i j).val), ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    rw [← map_nsmul,smul_add,smul_comm N (m i j),← map_nsmul,hQ,(shift i j).property,add_zero,hmark]
  · intro i j
    dsimp only [shift]
    rw [map_add,map_add,windowBettiPeriod W B b d β matchB φ cast (v i j),map_add,hz,hU]
  · intro i j
    dsimp only
    rw [hv,nsmul_eq_mul,nsmul_eq_mul]
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp
    <;> ring

#print axioms chainRootMarkedDivision
end Q484.JointCrystal
