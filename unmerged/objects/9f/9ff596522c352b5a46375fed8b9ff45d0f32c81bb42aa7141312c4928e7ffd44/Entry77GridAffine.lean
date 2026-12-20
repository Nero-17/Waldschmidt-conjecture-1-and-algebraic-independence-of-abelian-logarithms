import Q484.Katz.Entry77JetPoint
import Q484.HeightComplex.PointManyGrid
import Q484.HeightFull.GridModelEquiv
import Q484.Crystal.AffineChart
namespace Q484.Katz
open Q484.Height Q484.Height.MarkedProjection Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {F K : Type} [Field F] [Field K] [CharZero K] (τ : F →+* ℂ) (σ : F →+* K)

theorem entry77GridShort {C : WeierstrassCurve.Affine ℂ}
    (π : ℂ → C.Point) (S X Y : ℂ → ℂ)
    (aff : ∀ z, S z ≠ 0 → ∃ h, π z = .some (X z) (Y z/2) h)
    (z : ℂ) (reg : S z ≠ 0) (x y : F)
    (matchPt : ∃ h, π z = .some (τ x) (τ y) h) :
    X z = τ x ∧ Y z = τ (2*y) := by
  obtain ⟨_,he⟩ := aff z reg
  obtain ⟨_,hg⟩ := matchPt
  obtain ⟨hx,hy⟩ := Point.some.inj (he.symm.trans hg)
  refine ⟨hx,?_⟩
  rw [map_mul,map_ofNat,← hy]
  ring

variable (U : WeierstrassCurve K) (D : WeierstrassCurve.Affine K)
    [U.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -U.c₄/48) (h6 : D.a₆ = -U.c₆/864)

theorem entry77GridLong (P : U.toAffine.Point) (x y : F)
    (matchPt : ∃ h, gridModelEquiv U.toAffine D h1 h2 h3 h4 h6 P =
      .some (σ x) (σ y) h) :
    σ x = affineCoords U.toAffine P false + U.b₂/12 ∧
    σ (2*y) = 2*affineCoords U.toAffine P true + U.a₁*affineCoords U.toAffine P false + U.a₃ := by
  obtain ⟨_,he⟩ := matchPt
  rw [← (gridModelEquiv U.toAffine D h1 h2 h3 h4 h6).symm_apply_apply P,he]
  change σ x = σ x - U.b₂/12 + U.b₂/12 ∧
    σ (2*y) = 2*(σ y-(U.a₁*(σ x-U.b₂/12)+U.a₃)/2) + U.a₁*(σ x-U.b₂/12) + U.a₃
  rw [map_mul,map_ofNat]
  constructor <;> ring

theorem entry77GridAffine {d : ℕ} {w : Values (F:=F) Entry77Labels}
    {A : FrameForms Entry77Labels d} {E : Entry77Axes → EllipticChart Entry77Labels}
    {p : Fin d → ℂ} (grid : GridManyValues τ w A E p)
    {C : WeierstrassCurve.Affine ℂ} (π : Fin 2 → ℂ → C.Point)
    (aff : ∀ i z, (E (some (),i)).S z ≠ 0 → ∃ h,
      π i z = .some ((E (some (),i)).X z) ((E (some (),i)).Y z/2) h)
    (P : Fin 2 → U.toAffine.Point)
    (matched : ∀ i, ∃ x y : F,
      (∃ h, π i (A.z (some (),i) p) = .some (τ x) (τ y) h) ∧
      (∃ h, gridModelEquiv U.toAffine D h1 h2 h3 h4 h6 (P i) = .some (σ x) (σ y) h)) :
    (∀ i, σ (w.W (some (),i)) = affineCoords U.toAffine (P i) false + U.b₂/12) ∧
    (∀ i, σ (w.W' (some (),i)) = 2*affineCoords U.toAffine (P i) true +
      U.a₁*affineCoords U.toAffine (P i) false + U.a₃) := by
  apply forall_and.mp
  intro i
  obtain ⟨x,y,hc,hk⟩ := matched i
  obtain ⟨hx,hy⟩ := entry77GridShort τ (π i) (E (some (),i)).S (E (some (),i)).X
    (E (some (),i)).Y (aff i) _ (grid.regular (some (),i)) x y hc
  have hw : w.W (some (),i) = x := τ.injective ((grid.wp (some (),i)).trans hx)
  have hw' : w.W' (some (),i) = 2*y := τ.injective ((grid.wp' (some (),i)).trans hy)
  rw [hw,hw']
  exact entry77GridLong σ U D h1 h2 h3 h4 h6 (P i) x y hk
#print axioms entry77GridAffine
end Q484.Katz
