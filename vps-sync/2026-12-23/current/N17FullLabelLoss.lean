import Mathlib

namespace Q484.Height
open scoped Classical
noncomputable section

abbrev N17FullLabel (N r : ℕ) :=
  ZMod N × (Fin (r*(r+1)/2) → ZMod N) × (Fin (r+2) → ZMod N × ZMod N)

variable {N r : ℕ} [NeZero N]

def n17TranslateLabels (ρ : ZMod N → Fin (r*(r+1)/2) → ZMod N)
    (t : ZMod N → Fin (r+2) → ZMod N × ZMod N) :
    N17FullLabel N r ≃ N17FullLabel N r where
  toFun x := (x.1, x.2.1 + ρ x.1, x.2.2 + t x.1)
  invFun x := (x.1, x.2.1 - ρ x.1, x.2.2 - t x.1)
  left_inv x := by simp
  right_inv x := by simp

def n17ZeroRows (e : N17FullLabel N r ≃ N17FullLabel N r) (j : Fin (r+2)) :=
  Finset.univ.filter (fun x => (e x).2.2 j = 0)

theorem n17ZeroRowsCard (e : N17FullLabel N r ≃ N17FullLabel N r) (j : Fin (r+2)) :
    (n17ZeroRows e j).card * N^2 = Fintype.card (N17FullLabel N r) := by
  let split : N17FullLabel N r ≃
      {x : N17FullLabel N r // x.2.2 j = 0} × (ZMod N × ZMod N) :=
    { toFun := fun x => (⟨(x.1,x.2.1,Function.update x.2.2 j 0),by simp⟩, x.2.2 j)
      invFun := fun y => (y.1.val.1,y.1.val.2.1,Function.update y.1.val.2.2 j y.2)
      left_inv := by
        rintro ⟨a,b,c⟩
        simp
      right_inv := by
        rintro ⟨⟨⟨a,b,c⟩,hc⟩,z⟩
        change c j = 0 at hc
        apply Prod.ext
        · apply Subtype.ext
          change (a,b,Function.update (Function.update c j z) j 0) = (a,b,c)
          rw [Function.update_idem, ← hc, Function.update_eq_self]
        · exact Function.update_self _ _ _ }
  let rows : ↥(n17ZeroRows e j) ≃ {x : N17FullLabel N r // x.2.2 j = 0} :=
    e.subtypeEquiv (by intro x; simp [n17ZeroRows])
  have h := Fintype.card_congr (split.trans (Equiv.prodCongr rows.symm (Equiv.refl _)))
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card, sq] using h.symm

theorem n17FullLabelLoss (e : N17FullLabel N r ≃ N17FullLabel N r) :
    (Finset.univ.biUnion (n17ZeroRows e)).card * N^2 ≤
      (r+2) * Fintype.card (N17FullLabel N r) := by
  refine (Nat.mul_le_mul_right (N^2) Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  simp only [n17ZeroRowsCard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, le_refl]

#print axioms n17ZeroRowsCard
#print axioms n17FullLabelLoss
end
end Q484.Height
