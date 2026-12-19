import Q484.MixedFull.ProductEnvelope
import Q484.Mixed.CharacterEnvelope

namespace Q484.Mixed
open MvPolynomial Q484.Local Q484.AddChange

variable {I T F X : Type} [Field F] [Fintype I] [Fintype T]

theorem characterLayer_rename (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (h : ℕ) :
    characterLayer I j N ζ a h = rename Sum.inr
      (C (∏ i, (ζ i : F) ^ a i) * expLayer ((j : F) / (N : F)) a h) := by
  classical
  simp [characterLayer, expLayer, Fintype.sum_sum_type]

theorem independentCharacterEnvelope [NumberField F] (P : X → MvPolynomial I F)
    {H : ℝ} (hP : jointEnvelope (fun z => ∃ x d, (P x).coeff d = z) H)
    (T : Type) [Fintype T] (J N : ℕ) (hN : 0 < N) (A : ℝ) :
    jointEnvelope (fun z => ∃ x, ∃ j h : ℕ, j ≤ N ∧ h ≤ J ∧
      ∃ (ζ : T → Fˣ) (a : T → ℤ), (∀ i, (ζ i : F) ^ N = 1) ∧
        (∑ i, |(a i : ℝ)|) ≤ A ∧ ∃ d,
          (rename Sum.inl (P x) * characterLayer I j N ζ a h).coeff d = z)
      (H + (Real.log ((N ^ J * J.factorial : ℕ) : ℝ) + J * Real.log (max 1 A))) := by
  refine (jointEnvelope_multiply hP (characterEnvelope (F := F) I T J N hN A) 1).mono ?_
    (by simp)
  rintro _ ⟨x,j,h,hj,hh,ζ,a,hζ,ha,d,rfl⟩
  rw [characterLayer_rename]
  rcases independentProductCoefficient (P x)
      (C (∏ i, (ζ i : F) ^ a i) * expLayer ((j : F) / (N : F)) a h) d with hz | ⟨b,c,hbc⟩
  · exact Or.inl hz
  refine Or.inr ⟨(P x).coeff b, (C (∏ i, (ζ i : F) ^ a i) *
    expLayer ((j : F) / (N : F)) a h).coeff c, 1, ⟨x,b,rfl⟩,
    ⟨j,h,hj,hh,ζ,a,hζ,ha,Finsupp.mapDomain Sum.inr c,?_⟩,le_rfl,by simpa using hbc⟩
  rw [characterLayer_rename, coeff_rename_mapDomain _ Sum.inr_injective]

end Q484.Mixed
