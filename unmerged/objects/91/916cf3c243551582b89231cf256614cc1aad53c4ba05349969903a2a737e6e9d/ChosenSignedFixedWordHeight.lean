import Q484.HeightFull.ChosenSignedJetFamily
import Q484.SignedFull.DirectFinalJetProductHeight
import Q484.PositiveSection.ZeroWordCore
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField Q484.Mixed
variable {X F U Y : Type} [Field F] [NumberField F] [Fintype X] {n : ℕ}
theorem signed_fixed_word_height (W : Fin n → X → MvPolynomial X F)
    (f : U → MvPolynomial X F) (z : Y → X → F) (J d : ℕ) (H G R : ℝ)
    (hd : ∀ u, (f u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ 2)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m, (f u).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m, (W i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R) :
    jointEnvelope (K := F) (fun a => ∃ y u, ∃ (k : Fin n → ℕ), (∑ i, k i) ≤ J ∧
      algebraicJet (fun i => zeroWordD W i) (aeval (z y)) (f u) k = a)
      (zeroWordHeight X n J d 2 H G + R * ↑(d + J*2) +
        Real.log (((↑(d + J*2) : ℝ) + 1)^Fintype.card X)) := by
  obtain ⟨P,hdeg,hcost,hval⟩ := zeroWordCore W f J d 2 H G hd he hf hw
  refine jetFamilyEnvelope (fun p : U × ↥(discIndices n J) => P p.1 p.2) z _ (d+J*2)
    (zeroWordHeight X n J d 2 H G) R (fun p => hdeg p.1 p.2)
    (hcost.mono ?_ le_rfl) hz ?_
  · rintro _ ⟨⟨u,k⟩,m,rfl⟩
    exact ⟨u,k,m,rfl⟩
  · rintro _ ⟨y,u,k,hk,rfl⟩
    exact ⟨y,(u,⟨k,(mem_discIndices _ _ _).mpr hk⟩),hval _ _ _⟩
#print axioms signed_fixed_word_height
end Q484.Signed.Direct
