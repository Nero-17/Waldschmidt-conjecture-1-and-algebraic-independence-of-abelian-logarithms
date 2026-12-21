import Q484.HeightFull.MarkedHeightUnique

namespace Q484.HeightFull
open Q484.Height Q484.AddChange
open scoped Classical
set_option maxHeartbeats 1200000
variable {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ) (C : ℝ)
    (para : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ C)

include hh norm para diff in
theorem markedHeightField {F : Type} [Field F] [NumberField F] {E : WeierstrassCurve.Affine F}
    (f : F →+* Ω) (model : (E.map f).toAffine = W) :
    let height := fun P => H (abscissaLift f model P)
    (∀ P, 0 ≤ height P) ∧ (∀ (n : ℕ) P, height (n • P) = (n : ℝ)^2 * height P) ∧
    (∀ x y, height (x+y) + height (x-y) = 2*height x + 2*height y) ∧
    (∀ x, |affineHeight (fun _ : Unit => markedX x) - 2*height x| ≤ C) ∧
    (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*height x + C) := by
  intro height
  obtain ⟨nn,scale,_,comp⟩ := abscissaComparison W h hh norm H C para diff
  refine ⟨fun _ => nn _,?_,?_,?_,fun x => comp F f _ _ (abscissaLift_X f model x)⟩
  · intro n P
    unfold height
    rw [map_nsmul,scale]
  · intro x y
    unfold height
    rw [map_add,map_sub,para]
  · intro x
    rw [← norm F f,abscissaLift_X f model]
    exact diff _

include hh norm para diff in
theorem markedHeightField_change {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : L →+* F) (g₂ g₃ : L)
    (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (f : F →+* Ω) (mf : ((markedShort (σ g₂) (σ g₃)).map f).toAffine = W)
    (a : (markedShort g₂ g₃).Point) :
    H (abscissaLift f mf (markedMapPoint σ g₂ g₃ a)) = H (abscissaLift l ml a) := by
  obtain ⟨_,sl,_,dl,_⟩ := markedHeightField W h hh norm H C para diff l ml
  obtain ⟨_,sf,_,df,_⟩ := markedHeightField W h hh norm H C para diff f mf
  refine markedHeightUnique (fun x => H (abscissaLift f mf (markedMapPoint σ g₂ g₃ x)))
    _ ?_ sl _ C ?_ dl a
  · intro n x
    rw [map_nsmul]
    exact sf n _
  · intro x
    have eq := df (markedMapPoint σ g₂ g₃ x)
    rw [markedMapPoint_X,← norm F f,← RingHom.comp_apply, norm L (f.comp σ)] at eq
    exact eq

#print axioms markedHeightField
#print axioms markedHeightField_change
end Q484.HeightFull
