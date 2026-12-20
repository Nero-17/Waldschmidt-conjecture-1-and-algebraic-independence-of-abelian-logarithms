import Q484.HeightFull.HValueJetSplit
import Q484.HeightComplex.RankArchDiskLongJet
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.CrystalFull.JetLabelLift
namespace Q484.HeightFull
open Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightDisk
open scoped Classical
variable {F L : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (M : WeierstrassCurve F) (D : WeierstrassCurve.Affine F) [M.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -M.c₄/48) (h6 : D.a₆ = -M.c₆/864)
set_option maxHeartbeats 2000000

theorem chosenJinXY (Q : D.Point) (hq : Q ≠ 0) :
    let Y := (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm Q
    markedX Q = affineCoords M.toAffine Y false + M.b₂/12 ∧
    markedY Q = 2*affineCoords M.toAffine Y true + M.a₁*affineCoords M.toAffine Y false + M.a₃ := by
  cases Q with
  | zero => exact (hq rfl).elim
  | some x y h =>
    change x = x-M.b₂/12+M.b₂/12 ∧
      2*y = 2*(y-(M.a₁*(x-M.b₂/12)+M.a₃)/2)+M.a₁*(x-M.b₂/12)+M.a₃
    constructor <;> ring

theorem chosenJinLabel {N : ℕ} (Q : D.Point) (kill : N • Q = 0) (hq : Q ≠ 0) :
    let e := centerRestrict N (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6)
    markedX Q = affineCoords M.toAffine (jetLabelPoint e Q) false + M.b₂/12 ∧
    markedY Q = 2*affineCoords M.toAffine (jetLabelPoint e Q) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e Q) false + M.a₃ := by
  intro e
  rw [jetLabelPoint_val e Q kill]
  exact chosenJinXY M D h1 h2 h3 h4 h6 Q hq

theorem chosenJinLongLabel {N : ℕ} (Q : D.Point) (kill : N • Q = 0) (hq : Q ≠ 0) :
    let P := (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm Q
    let e := AddEquiv.refl (killedBy N M.toAffine.Point)
    N • P = 0 ∧ P ≠ 0 ∧
    markedX Q = affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12 ∧
    markedY Q = 2*affineCoords M.toAffine (jetLabelPoint e P) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃ := by
  intro P e
  have hp : N • P = 0 := by unfold P; rw [← map_nsmul,kill,map_zero]
  refine ⟨hp,(map_ne_zero_iff _ (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm.injective).mpr hq,?_⟩
  unfold e
  rw [jetLabelPoint_refl P hp]
  exact chosenJinXY M D h1 h2 h3 h4 h6 Q hq
#print axioms chosenJinLongLabel

variable (g : F →+* L) [(M.map g).IsElliptic]
    (s4 : g D.a₄ = -(M.map g).c₄/48) (s6 : g D.a₆ = -(M.map g).c₆/864)
    {B : Type} [AddCommGroup B] (φ : B ≃+ D.Point)

theorem chosenJinActual (x : B) (hx : φ x ≠ 0) :
    let Y := (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm (φ x)
    let inc := (rankArchDiskLong D g (M.map g) h1 h2 h3 s4 s6).comp φ.toAddMonoidHom
    jetPointMap M g Y = inc x ∧
    affineCoords M.toAffine Y false + M.b₂/12 = markedX (φ x) ∧
    2*affineCoords M.toAffine Y true + M.a₁*affineCoords M.toAffine Y false + M.a₃ = markedY (φ x) := by
  obtain ⟨ex,ey⟩ := chosenJinXY M D h1 h2 h3 h4 h6 (φ x) hx
  exact ⟨(rankArchDiskLongJet M D g h1 h2 h3 h4 h6 s4 s6 _).symm,ex.symm,ey.symm⟩

theorem chosenJinTorsion {N : ℕ} (x : B) (kill : N • x = 0) :
    let e := centerRestrict N (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6)
    let inc := (rankArchDiskLong D g (M.map g) h1 h2 h3 s4 s6).comp φ.toAddMonoidHom
    jetPointMap M g (jetLabelPoint e (φ x)) = inc x := by
  intro e inc
  rw [jetLabelPoint_val e (φ x) (by rw [← map_nsmul,kill,map_zero])]
  exact (rankArchDiskLongJet M D g h1 h2 h3 h4 h6 s4 s6 (φ x)).symm
#print axioms chosenJinLabel
#print axioms chosenJinActual
#print axioms chosenJinTorsion
end Q484.HeightFull
