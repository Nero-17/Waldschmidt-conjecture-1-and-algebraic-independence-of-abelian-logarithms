import Q484.HeightFull.MarkedHeightField
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height Q484.AddChange WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
theorem chainNodeUniversalHeight {Ω K F : Type} [Field Ω] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (E : WeierstrassCurve.Affine K)
    (W : WeierstrassCurve.Affine Ω) (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (L : Type) [Field L] [NumberField L] (f : L →+* Ω) (x : L),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ) (C : ℝ)
    (para : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ C)
    (k : K →+* Ω) (mk : (E.map k).toAffine = W)
    (f : F →+* Ω) (mf : ((E.baseChange F).map f).toAffine = W) :
    let j := abscissaPoint E (algebraMap K F)
    let height := fun a => H (abscissaLift k mk a)
    let hF := fun a => H (abscissaLift f mf a)
    (∀ a, hF (j a) = height a) ∧ (∀ x, 0 ≤ hF x) ∧
    (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) ∧
    (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) ∧
    (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + C) := by
  intro j height hF
  obtain ⟨_,sk,_,dk,_⟩ := markedHeightField W h hh norm H C para diff k mk
  obtain ⟨nn,sf,pf,df,cf⟩ := markedHeightField W h hh norm H C para diff f mf
  refine ⟨?_,nn,sf,pf,cf⟩
  intro a
  refine markedHeightUnique (fun x => hF (j x)) height ?_ sk _ C ?_ dk a
  · intro n x
    rw [map_nsmul]
    exact sf n _
  · intro x
    have ax : markedX (j x) = algebraMap K F (markedX x) := by
      cases x with
      | zero => exact (map_zero (algebraMap K F)).symm
      | some _ _ _ => rfl
    have eq := df (j x)
    rw [ax,← norm F f,← RingHom.comp_apply,norm K (f.comp (algebraMap K F))] at eq
    exact eq
#print axioms chainNodeUniversalHeight
end Q484.JointCrystal
