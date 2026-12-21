import Q484.MixedFull.MixedGridEnvelope
import Q484.PositiveSection.ZeroWordPresentation
import Q484.PositiveSection.ZeroWordSection

namespace Q484.Mixed
open Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {dim n l : ℕ} {T ρ U F Y : Type} [Field F] [NumberField F] [Fintype ρ]

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)

noncomputable def mixedGridWordCost (ρ : Type) [Fintype ρ] (dim l A J d b : ℕ) (H G B : ℝ) :=
  zeroDiscHeight ρ dim l A J (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G) +
    B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) +
    Real.log ((((A+J+(d+(A+J)*b) : ℕ) : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) +
    Real.log ((((2*(A+J)+A : ℕ) : ℝ)+1)^Fintype.card (Fin dim ⊕ (Fin dim × Fin dim)))

theorem mixedDiscWordEnvelope (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (A J : ℕ) (q : U → MvPolynomial (Σ₀) F)
    (W : Fin l → (Σ₀) → MvPolynomial (Σ₀) F)
    (d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (coord : Y → (Σ₀) → F)
    (hx : jointEnvelope (K := F) (fun z => ∃ y i, coord y i = z) B)
    (a : Y → (Σ₀) → (Fin l → ℕ) → F)
    (ha : ∀ y i, algebraicJet (fun t => zeroWordD W t) (aeval (coord y)) (X i) = a y i) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ j : Fin l → ℕ, (∑ i,j i) ≤ J ∧
      ∃ m, (mixedDiscJet e h (coord y (.inl ())) A J (letterCoeff (q u) (a y)) j).coeff m = z)
      (mixedGridWordCost ρ dim l A J d b H G B) := by
  obtain ⟨P,hdP,hcP,hp⟩ := zeroWordSection W q (A+J) d b H G hd he hc hw
  obtain ⟨W₁,hw₁,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg,hcost⟩ := zeroDiscCost h A J Sum.inl P _ _ _ hdP hcP W₁ hw₁ hwdeg hwcost
  let R := fun t : U × ((Fin l → ℕ) × ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ)) =>
    zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
  let jet := fun t : U × Y × (Fin l → ℕ) =>
    discJet h (coord t.2.1 (.inl ())) A J (letterCoeff (q t.1) (a t.2.1)) t.2.2
  have hh : jointEnvelope (K := F) (fun z => ∃ t m, (jet t).coeff m = z)
      (zeroDiscHeight ρ dim l A J (zeroWordHeight (Σ₀) l (A+J) d b H G) + B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) +
        Real.log ((((A+J+(d+(A+J)*b) : ℕ) : ℝ)+1)^Fintype.card (Σ₀))) := by
    refine mixedFamilyEval R coord _ (A+J+(d+(A+J)*b)) (zeroDiscHeight ρ dim l A J (zeroWordHeight (Σ₀) l (A+J) d b H G)) B
      hdeg hcost hx ?_
    rintro _ ⟨⟨u,y,j⟩,m,rfl⟩
    refine ⟨y,(u,j,m),?_⟩
    have he := zeroDiscEval h A J Sum.inl (P u) j m (coord y) _ (fun k => hp u k (coord y) (a y) (ha y))
    exact he
  apply jointWithZero (mixedSpecializeEnvelope jet
    (fun t => discParameterDegree h _ A J _ _) hh)
  rintro _ ⟨u,y,j,_,m,rfl⟩
  change (rename e (zeroSpecialize (jet (u,y,j)))).coeff m = 0 ∨ _
  by_cases hz : (rename e (zeroSpecialize (jet (u,y,j)))).coeff m = 0
  · exact Or.inl hz
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e _ m hz
  exact Or.inr ⟨(u,y,j),a,(coeff_rename_mapDomain e e.injective _ _).symm⟩

end Q484.Mixed
