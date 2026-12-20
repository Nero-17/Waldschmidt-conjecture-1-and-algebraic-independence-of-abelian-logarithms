import Q484.HeightFull.ChosenShiftTaylor
namespace Q484.Signed.Direct
open MvPowerSeries
variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 900000

theorem chosenShiftLinear (f g : ℕ → MvPowerSeries (Fin d) K)
    (T U V : MvPowerSeries (Fin d) K) (u v : Fin d → K)
    (h0 : ∀ n, HasSum (fun h : ℕ => constantCoeff (f (n+h)) / (h.factorial : K) *
      constantCoeff T ^ h) (constantCoeff (g n) - if n = 0 then constantCoeff V else 0))
    (hf : ∀ n j, pderiv j (f n) = C (u j) * f (n+1) + if n = 0 then pderiv j U else 0)
    (hg : ∀ n j, pderiv j (g n) = C (u j + v j) * g (n+1) + if n = 0 then pderiv j (U+V) else 0)
    (ht : ∀ j, pderiv j T = C (v j)) (hu : constantCoeff U = 0) :
    ∀ m, HasSum (fun h => coeff m (chosenShiftTerm f T 0 h + if h = 1 then V else 0))
      (coeff m (g 0)) := by
  let a := fun n => f n - if n = 0 then U else 0
  let b := fun n => g n - if n = 0 then U+V else 0
  have h : ∀ m n, HasSum (fun l => coeff m (chosenShiftTerm a T n l)) (coeff m (b n)) := by
    apply chosenShiftTaylor a b T u v _ _ _ ht
    · intro n
      simpa [a,b,apply_ite constantCoeff,hu] using h0 n
    · intro n j
      by_cases hn : n = 0 <;> simp [a,hf,hn]
    · intro n j
      by_cases hn : n = 0 <;> simp [b,hg,hn]
  intro m
  have hs (j : ℕ) (z : K) : HasSum (fun l : ℕ => if l = j then z else 0) z := by
    simpa using hasSum_single (f := fun l : ℕ => if l = j then z else 0) j
      (fun l hl => by simp [hl])
  convert ((h m 0).add (hs 0 (coeff m U))).add (hs 1 (coeff m V)) using 1
  · funext l
    by_cases hl : l = 0
    · subst l; simp [a,chosenShiftTerm]
    · simp [a,chosenShiftTerm,hl,apply_ite (coeff m)]
  · simp [b]; abel
#print axioms chosenShiftLinear
end Q484.Signed.Direct
