import Q484.HeightFull.ChosenSignedLiftedIdeal

namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor
open Q484.HeightGrid Q484.Smooth NumberField MvPolynomial

variable {F Z T A X U V I J S W Y : Type} [Field F] [NumberField F]
    (cut : ℕ) (terms : Z → ℕ → Finset T) (q : Z → ℕ → T → MvPolynomial A F)
    {D : Ideal (𝓞 F)}

theorem signed_psi_cut_ideal
    (P : Z → ℕ → T → (A →₀ ℕ) → Matrix X X (MvPolynomial U F))
    (hp : ∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support,
      ∀ i j, gridIdealClear D (P u h t m i j)) (u : Z) (i j : X) :
    gridIdealClear D (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h,
      ∑ m ∈ (q u h t).support, P u h t m i j) := by
  refine gridIdealClear.sum _ _ _ fun h hh => ?_
  refine gridIdealClear.sum _ _ _ fun t ht => ?_
  exact gridIdealClear.sum _ _ _ fun m hm => hp u h hh t ht m hm i j

theorem signed_psi_cut_lifted_ideal [Fintype X] [DecidableEq X] (w : ℕ)
    (P : Z → ℕ → T → (A →₀ ℕ) → Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right : Matrix X X F) (lift : Z → Matrix X X F)
    (words : W → List Z) (out : Matrix Y X F) (input : Matrix X Y F)
    {E L dout din : Ideal (𝓞 F)} {n : ℕ}
    (hD : D ≠ ⊥) (hE : E ≠ ⊥) (hL : L ≠ ⊥) (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (hp : ∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support,
      ∀ i j, gridIdealClear D (rename signedSlot (P u h t m i j)))
    (hr : ∀ i j, IdealClears E (right i j))
    (hlift : ∀ z i j, IdealClears L (lift z i j))
    (ho : ∀ i j, IdealClears dout (out i j))
    (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ n) :
    let pol := fun u => Matrix.of fun i j => ∑ h ∈ Finset.range (cut+1),
      ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support, P u h t m i j
    let op := fun z => pol z * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift z).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    let den := dout * ((D*E*L)^n * din)
    den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm dout +
      (n * (normalizedLogNorm D + normalizedLogNorm E + normalizedLogNorm L) + normalizedLogNorm din) ∧
    ∀ l k, gridIdealClear den
      (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
        (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k) := by
  intro pol
  refine signed_lifted_ideal w pol right lift words out input hD hE hL hdo hdi ?_ hr hlift ho hi hl
  intro u i j
  simp only [pol,Matrix.of_apply,map_sum]
  exact signed_psi_cut_ideal cut terms q (fun u h t m => (P u h t m).map (rename signedSlot))
    hp u i j

#print axioms signed_psi_cut_ideal
#print axioms signed_psi_cut_lifted_ideal
end Q484.JointCrystal
