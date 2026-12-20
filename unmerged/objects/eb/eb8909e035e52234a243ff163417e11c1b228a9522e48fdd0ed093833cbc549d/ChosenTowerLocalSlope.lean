import Q484.SignedFull.DirectPsiManyCoord
import Q484.CrystalFull.JetModelSlopeAlgebraic
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped Classical
variable {k F B : Type} [Field k] [DecidableEq k] [Field F] [CharZero F] [DecidableEq F]
    [AddCommGroup B] {N : ℕ} (D : WeierstrassCurve k) (M : WeierstrassCurve F)
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (φ : B ≃+ D.toAffine.Point)

theorem chosenTowerLocalSlope (coord : D.toAffine.Point → Fin 3 → F)
    (law : JetModelSlopeLaw D M e (fun a => coord a 0)) :
    JetModelSlopeLaw D M e (fun a => (coord ∘ φ) (φ.symm a) 0) := by
  simpa only [Function.comp_apply, AddEquiv.apply_symm_apply] using law

theorem chosenTowerLocalSlopeAt (coordinates : B → Fin 3 → F)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D M e b)
    (h : ∀ a, N • a = 0 → a ≠ 0 → coordinates (φ.symm a) 0 = b a) :
    JetModelSlopeLaw D M e (fun a => coordinates (φ.symm a) 0) := by
  intro T U ht hu nt nu sep
  have hs : N • (T+U) = 0 := by rw [nsmul_add,ht,hu,add_zero]
  have ns : T+U ≠ 0 := by
    intro he
    exact sep ((trace_slope_coordinate_iff D.toAffine T U nt nu).mpr
      (.inr (eq_neg_of_add_eq_zero_left ((add_comm U T).trans he))))
  simp only [h T ht nt,h U hu nu,h (T+U) hs ns]
  exact law T U ht hu nt nu sep

theorem chosenTowerLocalSlopePsi (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D M e b) :
    JetModelSlopeLaw D M e (fun a => (psiManyCoord D M e b ∘ φ) (φ.symm a) 0) := by
  refine chosenTowerLocalSlopeAt D M e φ _ b law ?_
  intro a _ ha
  simp only [Function.comp_apply, AddEquiv.apply_symm_apply,psiManyCoord,if_neg ha]
  rfl

theorem chosenTowerLocalSlopeExists [M.IsElliptic] (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :
    ∃ b, JetModelSlopeLaw D M e b ∧
      JetModelSlopeLaw D M e (fun a => (psiManyCoord D M e b ∘ φ) (φ.symm a) 0) := by
  obtain ⟨b,law⟩ := jetModelSlope_algebraic D M e pos card
  exact ⟨b,law,chosenTowerLocalSlopePsi D M e φ b law⟩

#print axioms chosenTowerLocalSlope
#print axioms chosenTowerLocalSlopeAt
#print axioms chosenTowerLocalSlopePsi
#print axioms chosenTowerLocalSlopeExists
end Q484.Signed.Direct

