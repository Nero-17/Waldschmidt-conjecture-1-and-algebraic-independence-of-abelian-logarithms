import Q484.Local.WeightedLetterIdentity
import Q484.HeightFull.ChosenPsiOrder
import Q484.HeightFull.ChosenIdealClear
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F : Type} [Field F] [NumberField F] {d : ℕ}
    {Q D L : Ideal (𝓞 F)}

private theorem psiRawConv {a b : (Fin d → ℕ) → F} {k : Fin d → ℕ}
    (ha : ∀ j ≤ k, IdealClears Q (a j)) (hb : ∀ j ≤ k, IdealClears D (b j)) :
    IdealClears (Q*D) (jetConvolution a b k) := by
  unfold jetConvolution
  refine IdealClears.sum fun ij hij => ?_
  have he : ij.1 + ij.2 = k := by simpa using hij
  exact (ha _ (le_self_add.trans_eq he)).mul (hb _ (le_add_self.trans_eq he))

private theorem psiRawOne (k : Fin d → ℕ) :
    IdealClears D (if k = 0 then (1:F) else 0) := by
  split
  · exact fun a _ => ⟨a,mul_one _⟩
  · exact fun a _ => ⟨0,by simp⟩

theorem psiRawClear (p : MvPolynomial V F) (raw : V → (Fin d → ℕ) → F)
    {E J : ℕ} (hd : p.totalDegree ≤ E) (hp : gridIdealClear Q p)
    (ha : ∀ i k, (∑ j, k j) ≤ J → IdealClears D (raw i k))
    (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    IdealClears (Q*D^E) (letterCoeff p raw k) := by
  have pow (i : V) (n : ℕ) : ∀ l ≤ k, IdealClears (D^n) (letterPower (raw i) n l) := by
    induction n with
    | zero => exact fun l _ => psiRawOne l
    | succ n ih =>
      intro l hl
      rw [letterPower,pow_succ]
      exact psiRawConv (fun j hj => ih j (hj.trans hl)) (fun j hj =>
        ha i j ((Finset.sum_le_sum fun r _ => (hj.trans hl) r).trans hk))
  have prod (m : V →₀ ℕ) (s : List V) :
      ∀ l ≤ k, IdealClears (D^(s.map fun i => m i).sum) (letterProduct raw m s l) := by
    induction s with
    | nil => exact fun l _ => psiRawOne l
    | cons i s ih =>
      intro l hl
      rw [List.map_cons,List.sum_cons,pow_add,letterProduct]
      exact psiRawConv (fun j hj => pow i _ j (hj.trans hl)) (fun j hj => ih j (hj.trans hl))
  unfold letterCoeff
  refine IdealClears.sum fun m hm => (hp m).mul ?_
  have h := prod m m.support.toList k le_rfl
  have he : (m.support.toList.map fun i => m i).sum = ∑ i ∈ m.support, m i := by simp
  rw [he] at h
  exact h.restrict (Ideal.pow_le_pow_right ((le_totalDegree hm).trans hd))

theorem psiRawOrd (v : FinitePlace F) (Q D L : Ideal (𝓞 F)) (E : ℕ)
    (h : emultiplicity v.maximalIdeal.asIdeal D ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (n : ℕ) (hn : Q*D^E ≤ v.maximalIdeal.asIdeal ^ n) :
    Q*L^E ≤ v.maximalIdeal.asIdeal ^ n := by
  simpa using chosenPsiOrder v Q 1 D 1 L 1 E 0 0 0 h le_rfl n (by simpa using hn)

#print axioms psiRawClear
#print axioms psiRawOrd
end Q484.Signed.Direct
