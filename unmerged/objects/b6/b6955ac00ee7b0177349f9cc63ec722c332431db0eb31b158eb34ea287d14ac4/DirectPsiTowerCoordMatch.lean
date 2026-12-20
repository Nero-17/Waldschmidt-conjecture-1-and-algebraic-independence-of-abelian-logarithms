import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.SignedFull.DirectPsiOrbitDenZero
import Q484.HeightFull.ChosenTowerLabel
import Q484.HeightFull.ChosenTowerCoord
namespace Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Division Q484.Main WeierstrassCurve.Affine
open Q484.Upper Q484.FourierCut Q484.JointCrystal Q484.Crystal Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F] [Algebra K F]
    [DecidableEq F] (M : ManyNodeVectorModel K) {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
include inj compat in
theorem psiTowerCoordMatch (v : ZMod N × ZMod N)
    (out : (β.symm v).val = 0 → (0 : M.A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ M.e ⁻¹ᵁ U K 2) :
    chosenTowerCoord M.E M.e M.s M.c M.k ((chosenTowerLabel M.E M.e β).symm v).val =
      ![M.value (M.pure β (β.symm v).val), gridAffineX W (φ (β.symm v).val),
        gridAffineY W (φ (β.symm v).val)] := by
  have pr := chosenTowerLabel_spec M.E M.e β v
  rw [M.pure_eq β _ _ pr ((chosenTowerLabel M.E M.e β).symm v).val.property]
  unfold chosenTowerCoord ManyNodeVectorModel.value
  dsimp only
  rw [pr]
  cases he : φ (β.symm v).val with
  | zero =>
    have hz := inj (he.trans (map_zero φ).symm)
    have ho := out hz
    rw [hz,dif_neg ho,dif_neg ho]
    change (0 : Fin 3 → F) = ![0,0,0]
    funext i
    fin_cases i <;> rfl
  | some x y h =>
    obtain ⟨hm,heq⟩ := compat _ x y h he
    rw [dif_pos hm,dif_pos hm,heq]
    rfl
#print axioms psiTowerCoordMatch

include inj compat in
theorem psiTowerCoordAll [Algebra F ℂ] (a b : K) (image : Set.range M.e = ↑(vectorCubicSet a b))
    (v : ZMod N × ZMod N) :
    chosenTowerCoord M.E M.e M.s M.c M.k ((chosenTowerLabel M.E M.e β).symm v).val =
      ![M.value (M.pure β (β.symm v).val), gridAffineX W (φ (β.symm v).val),
        gridAffineY W (φ (β.symm v).val)] := by
  apply psiTowerCoordMatch M β W φ inj compat v
  intro _
  letI := NormedField.induced F ℂ (algebraMap F ℂ) (algebraMap F ℂ).injective
  obtain ⟨t,ht,eq⟩ := vectorFieldInfinity (F := F) M.e a b M.he image
  have hz : ¬inChart (t.toMul.left ≫ M.e) 2 := by
    intro hm
    apply (affineCoord_ne (t.toMul.left ≫ M.e) 1 ht 2).mpr hm
    exact (chartEval M.e 1 t.toMul ht 2).symm.trans (congrFun eq 2)
  have hzero : t = 0 := by
    apply inj
    rw [map_zero]
    cases h : φ t with
    | zero => rfl
    | some x y hxy => exact (hz (compat t x y hxy h).choose).elim
  subst t
  exact hz


include inj compat in
theorem psiTowerPointMatch {I : Type} [LinearOrder I] {d : ℕ} [Algebra F ℂ]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (a b : K) (image : Set.range M.e = ↑(vectorCubicSet a b))
    (e : Fin d ≃ Col I (PairIndex I)) (root : ZMod N → F)
    (y : Multiplicative (Fin d → ZMod N)) :
    chosenGeneratorPoint e (chosenTowerLabel M.E M.e β)
      (chosenTowerCoord M.E M.e M.s M.c M.k) root y =
    chosenManyGeneratorPoint e (rawWindowBasis M M β β)
      (rawWindowCoord M M β β W W φ φ) root y := by
  let w := y.toAdd ∘ e.symm
  have h := psiTowerCoordAll M β W φ inj compat a b image
  funext j
  rcases j with j | (⟨i | (i | i),r⟩ | j)
  · rfl
  · exact congrFun (h ((columnSplit I N w).1.2.1 i)) r
  · exact congrFun (h ((columnSplit I N w).2.2 0 i,(columnSplit I N w).2.2 1 i)) r
  · exact congrFun (h ((columnSplit I N w).2.1 0 i,(columnSplit I N w).2.1 1 i)) r
  · rfl
#print axioms psiTowerCoordAll
#print axioms psiTowerPointMatch
end Q484.Signed.Direct
