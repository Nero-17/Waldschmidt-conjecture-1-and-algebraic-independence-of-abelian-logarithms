import JMapBridgeN6JetThreeBoundaryFromSeries

namespace Q484.Arch

private theorem n6PairNorm {I : Type} (A B : I → ℂ)
    (ha : Summable (fun i => ‖A i‖)) (hb : Summable (fun i => ‖B i‖)) :
    Summable (fun p : I × I => ‖A p.1 * B p.2‖) :=
  Summable.mul_norm (f := A) (g := B) ha hb

private theorem n6PairTwist {I : Type} (A m : I → ℂ)
    (ha : Summable (fun i => ‖A i‖)) (hm : ∀ i, ‖m i‖ = 1) :
    Summable (fun i => ‖A i * m i‖) := by
  refine ha.congr ?_
  intro i
  rw [norm_mul, hm, mul_one]

private theorem n6PairSum {I R : Type} [NormedRing R] [CompleteSpace R]
    (F G : I → R) {u v : R}
    (hf : HasSum F u) (hg : HasSum G v)
    (hF : Summable (fun i => ‖F i‖)) (hG : Summable (fun i => ‖G i‖)) :
    HasSum (fun p : I × I => F p.1 * G p.2) (u * v) := by
  have product : Summable (fun p : I × I => F p.1 * G p.2) :=
    summable_mul_of_summable_norm (f := F) (g := G) hF hG
  exact HasSum.mul (f := F) (g := G) hf hg product

private theorem n6PairCoeff {d : ℕ} (a b r : ℂ) (i j : Fin d → ℕ) :
    a * b * r ^ (∑ k, (i+j) k) =
      (a * r ^ (∑ k, i k)) * (b * r ^ (∑ k, j k)) := by
  have deg : (∑ k, (i+j) k) = (∑ k, i k) + ∑ k, j k :=
    by simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [deg, pow_add]
  exact mul_mul_mul_comm _ _ _ _

private theorem n6PairMono {d : ℕ} (x : Fin d → ℂ) (i j : Fin d → ℕ) :
    (∏ k, x k ^ ((i+j) k)) = (∏ k, x k ^ i k) * ∏ k, x k ^ j k := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => pow_add (x k) (i k) (j k)

private theorem n6PairUnit {d : ℕ} (x : Fin d → ℂ) (hx : ∀ k, ‖x k‖ = 1)
    (i : Fin d → ℕ) : ‖∏ k, x k ^ i k‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun k _ => by rw [norm_pow, hx, one_pow]

/- N6Jet, TeX 868. For orig = f * exp(z+y), supply ha from the original
factor and hb from the exponential in the same radius coordinates. Group
these pairs by i+j before passing the resulting orig series to the first
argument of n6JetThreeBoundaryFromSeries. The two factor expansions and
the comparison with the section remain inputs of that application. -/
theorem n6JetSeriesProductExpansion {d : ℕ} {rad : ℝ}
    {a b : (Fin d → ℕ) → ℂ} {f g : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g) :
    Summable (fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
      ‖a ij.1 * b ij.2 * (rad : ℂ) ^ (∑ k, (ij.1 + ij.2) k)‖) ∧
    ∀ x : Fin d → ℂ, (∀ k, ‖x k‖ = 1) →
      HasSum (fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
        a ij.1 * b ij.2 * (rad : ℂ) ^ (∑ k, (ij.1 + ij.2) k) *
          ∏ k, x k ^ ((ij.1 + ij.2) k)) (f x * g x) := by
  let A := fun i : Fin d → ℕ => a i * (rad : ℂ) ^ (∑ k, i k)
  let B := fun i : Fin d → ℕ => b i * (rad : ℂ) ^ (∑ k, i k)
  constructor
  · refine (n6PairNorm A B ha.1 hb.1).congr ?_
    intro p
    exact congrArg (fun z : ℂ => ‖z‖)
      (n6PairCoeff (a p.1) (b p.2) (rad : ℂ) p.1 p.2).symm
  intro x hx
  let m := fun i : Fin d → ℕ => ∏ k, x k ^ i k
  have unit := n6PairUnit x hx
  have paired := n6PairSum (fun i => A i * m i) (fun i => B i * m i)
    (u := f x) (v := g x) (ha.2 x hx) (hb.2 x hx)
    (n6PairTwist A m ha.1 unit) (n6PairTwist B m hb.1 unit)
  refine paired.congr_fun ?_
  intro p
  rw [n6PairCoeff (a p.1) (b p.2) (rad : ℂ) p.1 p.2, n6PairMono x p.1 p.2]
  exact mul_mul_mul_comm (A p.1) (B p.2) (m p.1) (m p.2)

#print axioms n6JetSeriesProductExpansion
end Q484.Arch
