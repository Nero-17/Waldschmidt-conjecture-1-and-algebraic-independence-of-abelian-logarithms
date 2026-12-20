import Q484.Crystal.ExceptionNeroPhysicalStep
namespace Q484.Crystal
open Polynomial
variable {K I Ω : Type} [Field K] [DecidableEq I]
noncomputable section

def neroCoeff (a b : I → Ω → K) (s : Finset I) (j : ℕ) (g : Ω) : K :=
  (∏ i ∈ s, neroLine (a i g) (b i g)).coeff j

theorem exceptionNeroPhysicalInsert (a b : I → Ω → K) (δ : I → I → K)
    (hd : ∀ i k g, a i g * b k g - b i g * a k g = δ i k)
    (S : Submodule K (Ω → K)) (w : Ω → K) (i : I) (s : Finset I)
    (hi : i ∉ s) (hn : (s.card:K)+1 ≠ 0)
    (up : ∀ j, neroCoeff a b (insert i s) j * w ∈ S)
    (low : ∀ k ∈ s, ∀ j, neroCoeff a b (s.erase k) j * w ∈ S)
    (j : ℕ) :
    (a i * neroCoeff a b s j * w ∈ S) ∧ (b i * neroCoeff a b s j * w ∈ S) := by
  let R := fun l : ℕ => ∑ k ∈ s, δ i k • (neroCoeff a b (s.erase k) l * w)
  have hr (l : ℕ) : R l ∈ S := S.sum_mem fun k hk => S.smul_mem _ (low k hk l)
  have cancel (f : Ω → K) (h : ((s.card:K)+1) • f ∈ S) : f ∈ S := by
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using S.smul_mem ((s.card:K)+1)⁻¹ h
  have eq (g : Ω) (l : ℕ) :=
    exceptionNeroPhysicalStep s (a i g) (b i g) (fun k => a k g) (fun k => b k g) l
  constructor
  · cases j with
    | zero =>
      have e : a i * neroCoeff a b s 0 * w = neroCoeff a b (insert i s) 0 * w := by
        funext g
        simp [neroCoeff, Finset.prod_insert hi, neroLine, coeff_zero_eq_constantCoeff]
      exact e.symm ▸ up 0
    | succ l =>
      apply cancel
      have e : ((s.card:K)+1) • (a i * neroCoeff a b s (l+1) * w) =
          ((s.card:K)-l) • (neroCoeff a b (insert i s) (l+1) * w) + R l := by
        funext g
        simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply, R,
          Finset.sum_apply, neroCoeff, Finset.prod_insert hi]
        simpa only [hd, add_mul, Finset.sum_mul, mul_assoc] using
          congrArg (fun x => x * w g) (eq g l).2
      rw [e]
      exact S.add_mem (S.smul_mem _ (up _)) (hr _)
  · apply cancel
    have e : ((s.card:K)+1) • (b i * neroCoeff a b s j * w) =
        ((j:K)+1) • (neroCoeff a b (insert i s) (j+1) * w) - R j := by
      funext g
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, R,
        Finset.sum_apply, neroCoeff, Finset.prod_insert hi]
      simpa only [hd, sub_mul, Finset.sum_mul, mul_assoc] using
        congrArg (fun x => x * w g) (eq g j).1
    rw [e]
    exact S.sub_mem (S.smul_mem _ (up _)) (hr _)

#print axioms exceptionNeroPhysicalInsert
end
end Q484.Crystal
