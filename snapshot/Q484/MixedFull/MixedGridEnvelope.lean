import Q484.MixedFull.MixedGridPolynomial
import Q484.MixedFull.MixedFamilyEval
import Q484.PositiveSection.ZeroDiscPresentation
import Q484.AddChange.LetterSum

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Criterion Q484.PositiveSection Q484.Spread Q484.Division MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n dim l N : ℕ} [NeZero N] {T U : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)
local notation "Y₀" => FullGrid (Fin n ⊕ T) N

theorem mixedGridPolynomialEnvelope (coord : Y₀ → (Σ₀) → F)
    (P : U → ↥(discIndices l (A+J)) → MvPolynomial (Σ₀) F)
    (d : ℕ) (H B : ℝ) (hfirst : ∀ y, coord y (.inl ()) = (y.1.val : F) / N)
    (hd : ∀ u k, (P u k).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ u k a, (P u k).coeff a = z) H)
    (hx : jointEnvelope (K := F) (fun z => ∃ y i, coord y i = z) B)
    (hp : ∀ u k y, eval (coord y) (P u k) = letterCoeff (q u)
      (mixedCoordinates e h C D ((y.1.val : F) / N)
        (fun i => (gridBlock 0 label y (i.map e)).1)) k.val) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ j : Fin l → ℕ, (∑ i,j i) ≤ J ∧
      ∃ m, (mixedGridPolynomial e h C D label y A J (q u) j).coeff m = z)
      (zeroDiscHeight ρ dim l A J H + B * ((A+J+d : ℕ) : ℝ) +
        Real.log ((((A+J+d : ℕ) : ℝ)+1)^Fintype.card (Σ₀)) +
        Real.log ((((2*(A+J)+A : ℕ) : ℝ)+1)^Fintype.card (Fin dim ⊕ (Fin dim × Fin dim)))) := by
  obtain ⟨W,hw,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg,hcost⟩ := zeroDiscCost h A J Sum.inl P d H _ hd hc W hw hwdeg hwcost
  let R := fun t : U × ((Fin l → ℕ) × ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ)) =>
    zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
  let jet := fun t : U × Y₀ × (Fin l → ℕ) =>
    discJet h ((t.2.1.1.val : F) / N) A J (letterCoeff (q t.1)
      (mixedCoordinates e h C D ((t.2.1.1.val : F) / N)
        (fun i => (gridBlock 0 label t.2.1 (i.map e)).1))) t.2.2
  have hh : jointEnvelope (K := F) (fun z => ∃ t m, (jet t).coeff m = z)
      (zeroDiscHeight ρ dim l A J H + B * ((A+J+d : ℕ) : ℝ) +
        Real.log ((((A+J+d : ℕ) : ℝ)+1)^Fintype.card (Σ₀))) := by
    refine mixedFamilyEval R coord _ (A+J+d) (zeroDiscHeight ρ dim l A J H) B
      hdeg hcost hx ?_
    rintro _ ⟨⟨u,y,j⟩,m,rfl⟩
    refine ⟨y,(u,j,m),?_⟩
    have he := zeroDiscEval h A J Sum.inl (P u) j m (coord y) _ (fun k => hp u k y)
    rw [hfirst] at he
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
