import Q484.SignedFull.DirectPsiRawWindowHeight
import Q484.HeightFull.ChosenTowerPoint
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
variable (W₀ W₁ : WeierstrassCurve.Affine K)
variable (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
variable (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
variable (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
variable (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
variable (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)


theorem chosenTowerWindow (c : I → F)
    (hc : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c j.val)⁻¹)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (x : ChosenGenerator I (PairIndex I) → F) (hx : x (.inl ()) = (r.val:F)/N)
    (h₁ : ∀ l t, x (.inr (.inl (.inr (.inl l),t))) =
      ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t)
    (h₀ : ∀ l t, x (.inr (.inl (.inr (.inr l),t))) =
      ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t)
    {ok : Prop} (ho : ok) (j : Unit × P (Labels (upperMarks (I:=I)))) :
    let v := manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b
    let pt := rawPsiPoint x c (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rawWindowMoving W₁ base φ₁ vec r z a b) (rawWindowTorus W₁ mark φ₁ tor r z a b)
    MvPolynomial.aeval pt (chosenTowerVar (I:=I) (F:=F) j) = ratio (point ok v) j := by
  intro v pt
  obtain ⟨hX,hB,hW,hW',hi,hy,hy'⟩ := Q484.Height.MarkedProjection.generators v ((Q484.Height.MarkedProjection.valid ok v).mpr ho)
  rcases j with ⟨_, _ | (_ | (⟨i,r'⟩ | ⟨⟨i,l⟩,r'⟩))⟩
  · change MvPolynomial.aeval pt (1 : MvPolynomial (PsiGenerator I (PairIndex I)) F) = _
    rw [map_one]
    simp [ratio,point,denom,ho]
  · change MvPolynomial.aeval pt (MvPolynomial.X (.inl (.inl ()))) = _
    rw [MvPolynomial.aeval_X]
    exact hx.trans hX.symm
  · change MvPolynomial.aeval pt (MvPolynomial.X (.inl (.inr (.inl (psiAxisEquiv I i,r'))))) = _
    rw [MvPolynomial.aeval_X]
    cases i with
    | inl i =>
      fin_cases r'
      · exact (hB (.inl i)).symm
      · exact (hW (.inl i)).symm
      · exact (hW' (.inl i)).symm
    | inr i =>
      rcases i with ⟨_|_,l⟩
      · fin_cases r'
        · exact (h₀ l 0).trans (hB (.inr (false,l))).symm
        · exact (h₀ l 1).trans (hW (.inr (false,l))).symm
        · exact (h₀ l 2).trans (hW' (.inr (false,l))).symm
      · fin_cases r'
        · exact (h₁ l 0).trans (hB (.inr (true,l))).symm
        · exact (h₁ l 1).trans (hW (.inr (true,l))).symm
        · exact (h₁ l 2).trans (hW' (.inr (true,l))).symm
  · cases i with
    | inr i => exact Empty.elim l
    | inl i =>
      let h : PairIndex I := ⟨(i,l.val),l.property⟩
      change MvPolynomial.aeval pt (MvPolynomial.X (![.inr h, .inl (.inr (.inr (h,true))), .inl (.inr (.inr (h,false)))] r')) = _
      rw [MvPolynomial.aeval_X]
      fin_cases r'
      · refine Eq.trans ?_ (hi (.inl i) l).symm
        change _ = (v.W (.inl i) - gridAffineX W₁ (φ₁ (mark i l)))⁻¹
        rw [hc]
        rfl
      · exact (hy (.inl i) l).symm
      · exact (hy' (.inl i) l).symm
#print axioms chosenTowerWindow
end
end Q484.Signed.Direct
