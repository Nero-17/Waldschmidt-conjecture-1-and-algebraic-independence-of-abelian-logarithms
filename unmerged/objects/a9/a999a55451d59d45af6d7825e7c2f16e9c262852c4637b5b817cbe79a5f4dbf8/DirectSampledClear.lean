import Q484.SignedFull.ClearSliceTerms
import Q484.HeightGrid.OrbitSampled

namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial NumberField
variable {X V F Ξ D : Type} [Field F] [NumberField F]

theorem weightedLetters_clear (base : Ξ → D → Matrix X X F)
    (weight : Ξ → D → MvPolynomial V F) (S : Finset D) {a b : ℕ}
    (ha : ∀ q d, d ∈ S → clearsGrid a (weight q d))
    (hb : ∀ q d, d ∈ S → ∀ i j, ∃ z : 𝓞 F, (b : F) * base q d i j = algebraMap (𝓞 F) F z)
    (q : Ξ) (i j : X) : clearsGrid (a*b) (weightedLetters base weight S q i j) := by
  simp only [weightedLetters, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  exact clearsGrid.sum _ _ _ (fun d hd => (ha q d hd).mul (clearsGrid.of_scalar (hb q d hd i j)))

variable [Fintype X] [DecidableEq X] {m s : ℕ}

theorem liftedLetters_clear (op : Ξ → Matrix X X (MvPolynomial V F))
    (corr : Matrix X X F) (lift : Ξ → Matrix X X F) {a b : ℕ}
    (hop : ∀ z i j, clearsGrid a ((op z * corr.map (C : F →+* MvPolynomial V F)) i j))
    (hlift : ∀ z i j, ∃ t : 𝓞 F, (b : F) * lift z i j = algebraMap (𝓞 F) F t)
    (z : Ξ) (i j : X) :
    clearsGrid (Nat.lcm a b) ((op z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C : Matrix X X (MvPolynomial V F)) i j) :=
  clearsGrid.add_same ((hop z i j).dvd (Nat.dvd_lcm_left _ _))
    ((clearsGrid.of_scalar (hlift z i j)).dvd (Nat.dvd_lcm_right _ _))

theorem sampled_clear (letters : Ξ → Matrix X X (MvPolynomial V F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    {a dw dc p dop : ℕ}
    (hletters : ∀ z i j, clearsGrid a (letters z i j))
    (hw : ∀ t j, j ∈ S → ∃ z : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F z)
    (hc : ∀ t i j, ∃ z : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F z)
    (hp : ∀ t z, (digits t z).length ≤ p)
    (hwop : dw*a^p ∣ dop) (hdc : dc ∣ dop) (t : Fin (m*s) × Bool) (i j : X) :
    clearsGrid dop (((∑ k ∈ S, (C (w t k) : MvPolynomial V F) • sampledOps letters digits u t k)
      + (c t).map C : Matrix X X (MvPolynomial V F)) i j) := by
  refine clearsGrid.weighted_ops (op := sampledOps letters digits u) ?_ hw hc hwop hdc t i j
  exact fun z k _ l r => (clearsGrid.word hletters (digits z (u z k)) l r).dvd
    (pow_dvd_pow _ (hp z _))

#print axioms weightedLetters_clear
#print axioms liftedLetters_clear
#print axioms sampled_clear
end Q484.Signed.Direct


