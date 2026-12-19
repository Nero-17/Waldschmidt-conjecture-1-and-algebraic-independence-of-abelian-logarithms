import Q484.Katz.Entry77GridMask

namespace Q484.Katz
open Q484.CrystalFull Q484.Height.ComplexFactor Q484.JointCrystal
open scoped Classical

theorem entry77GridMaskFamily {d : ℕ} (h : Fin d ≃ Letter Unit) (N : ℕ) [NeZero N]
    {S I : Type} {R : ℝ} (hr : 2 ≤ R) (hN : 4 ≤ N)
    (hs : R^62 ≤ (N:ℝ)) {c : ℕ} (hc : (c:ℝ) ≤ R)
    (J₀ : ℕ) (prec : ℝ)
    (err : S → I → Multiplicative (Fin (d+1) → ZMod N) →
      Multiplicative (Fin (d+1) → ZMod N) → (Fin (d+1) → ℕ) → ℝ)
    (run : ∀ s : S, ∃ shift : Equiv.Perm (Multiplicative (Fin (d+1) → ZMod N)),
      ∀ u (x : Multiplicative (Fin (d+1) → ZMod N)), x.toAdd ∉ entry77GridSmall h N →
        ∀ j, (∑ t, j t) ≤ J₀ → err s u x (shift x) j ≤ (2:ℝ)^(-40*prec)) :
    ∃ shift : S → Equiv.Perm (Multiplicative (Fin (d+1) → ZMod N)),
    ∃ small : S → I → Finset (Multiplicative (Fin (d+1) → ZMod N)),
      (∀ s u, ((small s u).card : ℝ)*R^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod N)) : ℝ)*c ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod N)) : ℝ)*R^31) ∧
      (∀ s u x, x ∉ small s u → ∀ j, (∑ t, j t) ≤ J₀ →
        err s u x (shift s x) j ≤ (2:ℝ)^(-40*prec)) := by
  choose shift good using run
  refine ⟨shift, fun _ _ => entry77GridMask h N,
    fun _ _ => entry77GridMask_budget h N hr hN hs hc, ?_⟩
  intro s u x hx
  exact good s u x ((entry77GridMask_notMem h N x).mp hx)

#print axioms entry77GridMaskFamily
end Q484.Katz

