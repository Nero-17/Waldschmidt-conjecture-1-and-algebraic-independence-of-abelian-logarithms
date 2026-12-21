import Q484.MixedFull.ProductJet

namespace Q484.Signed.Direct
open Q484.Mixed Q484.Smooth Q484.Arch
variable {Y K R A : Type} [DecidableEq Y] [NormedField K] [Zero R] [Zero A] {n J : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem productJet_zeroColumn (a : Y → (Fin n → ℕ) → A)
    (y : Y) (k : Fin n → ℕ) (hk : (∑ i, k i) < J)
    (hz : jetDegree (0 : Fin n → ℕ) < J) :
    productJet J a (⟨k,hk⟩,y) (⟨0,hz⟩,y) = a y k := by
  have h : (0 : Fin n → ℕ) ≤ k := fun i => Nat.zero_le _
  simp only [productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk]
  split
  · rw [tsub_zero]
  · rename_i he
    exact (he ⟨rfl,h⟩).elim

theorem finalJetUnpackMap (a : Y → (Fin n → ℕ) → A) (b : Y → (Fin n → ℕ) → R)
    (σ : A → K) (ψ : R → K) {ε : ℝ}
    (h : ∀ i j, ‖σ (productJet J a i j) - ψ (productJet J b i j)‖ ≤ ε)
    (y : Y) (k : Fin n → ℕ) (hk : (∑ i, k i) < J) :
    ‖σ (a y k) - ψ (b y k)‖ ≤ ε := by
  have hz : jetDegree (0 : Fin n → ℕ) < J := by
    simpa [jetDegree] using (lt_of_le_of_lt (Nat.zero_le _) hk)
  simpa only [productJet_zeroColumn a y k hk hz,productJet_zeroColumn b y k hk hz] using
    h (⟨k,hk⟩,y) (⟨0,hz⟩,y)

theorem finalJetUnpack (a : Y → (Fin n → ℕ) → K) (b : Y → (Fin n → ℕ) → R)
    (ψ : R → K) {ε : ℝ}
    (h : ∀ i j, ‖productJet J a i j - ψ (productJet J b i j)‖ ≤ ε)
    (y : Y) (k : Fin n → ℕ) (hk : (∑ i, k i) < J) :
    ‖a y k - ψ (b y k)‖ ≤ ε :=
  finalJetUnpackMap (J := J) a b id ψ h y k hk

#print axioms finalJetUnpack
end Q484.Signed.Direct
