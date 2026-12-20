import Q484.MixedFull.ProductJet
import Q484.MixedFull.RightGrid
import Q484.SignedFull.DirectSampledClear

namespace Q484.Signed.Direct
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.HeightGrid MvPolynomial NumberField
open scoped Classical
variable {F G V : Type} [Field F] [NumberField F] [DecidableEq G] {d J a b c e : ℕ}
local notation "X₀" => (JetIndex d J × G)
set_option maxHeartbeats 2000000

theorem productJet_clear (poly : G → (Fin d → ℕ) → MvPolynomial V F)
    (hp : ∀ y j, (∑ t, j t) ≤ J → clearsGrid a (poly y j))
    (i j : X₀) : clearsGrid a (productJet J poly i j) := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  by_cases h : i.2 = (1 : Equiv.Perm G) j.2 ∧ j.1.val ≤ i.1.val
  · rw [if_pos h]
    apply hp
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  · rw [if_neg h]
    exact ⟨0, by simp⟩

variable [Fintype G]
theorem productJet_mul_clear (poly : G → (Fin d → ℕ) → MvPolynomial V F)
    (T : Matrix X₀ X₀ F)
    (hp : ∀ y j, (∑ t, j t) ≤ J → clearsGrid a (poly y j))
    (ht : ∀ i j, ∃ k : 𝓞 F, (b : F) * T i j = algebraMap (𝓞 F) F k)
    (i j : X₀) :
    clearsGrid (a*b) ((productJet J poly * T.map (C : F →+* MvPolynomial V F)) i j) := by
  exact clearsGrid.matrix_mul (productJet_clear poly hp) (fun i j => clearsGrid.of_scalar (ht i j)) i j

theorem sheared_clear {X : Type} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (raw : Matrix X X (MvPolynomial V F)) (corr lift : Matrix X X F)
    (hp : ∀ i j, clearsGrid a (raw i j))
    (hc : ∀ i j, ∃ k : 𝓞 F, (c : F) * corr i j = algebraMap (𝓞 F) F k)
    (hl : ∀ i j, ∃ k : 𝓞 F, (e : F) * lift i j = algebraMap (𝓞 F) F k)
    (i j : X) :
    clearsGrid (Nat.lcm (a*c) e) (rightGrid π raw corr lift i j) := by
  have h : ∀ x y, clearsGrid a (waveShear π raw x y) := fun x y => hp (π x) (π y)
  have k : ∀ x y, clearsGrid c (((waveShear π corr).map (C : F →+* MvPolynomial V F)) x y) :=
    fun x y => clearsGrid.of_scalar (hc (π x) (π y))
  exact clearsGrid.add_same ((clearsGrid.matrix_mul h k i j).dvd (Nat.dvd_lcm_left _ _))
    ((clearsGrid.of_scalar (hl i j)).dvd (Nat.dvd_lcm_right _ _))

theorem productJet_sheared_clear (poly : G → (Fin d → ℕ) → MvPolynomial V F)
    (T : Matrix X₀ X₀ F) (π : Equiv.Perm X₀) (corr lift : Matrix X₀ X₀ F)
    (hp : ∀ y j, (∑ t, j t) ≤ J → clearsGrid a (poly y j))
    (ht : ∀ i j, ∃ k : 𝓞 F, (b : F) * T i j = algebraMap (𝓞 F) F k)
    (hc : ∀ i j, ∃ k : 𝓞 F, (c : F) * corr i j = algebraMap (𝓞 F) F k)
    (hl : ∀ i j, ∃ k : 𝓞 F, (e : F) * lift i j = algebraMap (𝓞 F) F k)
    (i j : X₀) :
    clearsGrid (Nat.lcm (a*b*c) e)
      (rightGrid π (productJet J poly * T.map (C : F →+* MvPolynomial V F)) corr lift i j) :=
  sheared_clear π _ corr lift (productJet_mul_clear poly T hp ht) hc hl i j

#print axioms productJet_sheared_clear
end Q484.Signed.Direct

