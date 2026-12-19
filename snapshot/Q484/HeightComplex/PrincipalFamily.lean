import Q484.HeightComplex.PrincipalChart
import Q484.HeightComplex.ChartBalls

namespace Q484.Height.FW
open MarkedProjection MvPolynomial Q484.Smooth
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {d : ℕ}

theorem chartFamily (P₀ : Periods) (E : EllipticChart K) (S : I → Finset ℂ)
    (fw : ∀ i, OneVariable P₀ (S i)) (ha : ∀ i, Addition P₀ E i (S i)) :
    ∃ (C r₀ : I → ℝ) (d₀ : I → ℕ) (b h : I → ℝ),
    (∀ i, 1 ≤ C i ∧ 0 < r₀ i ∧ 0 ≤ b i ∧ 0 ≤ h i) ∧
    ∀ (ι : Type) (A : FrameForms K d) (X : Set (Fin d → ℂ)) (L : ι → I → ℂ → ℂ)
      (r : ℝ) (B : I → ℝ) (M D : ℕ) (H U : ℝ),
    (∀ u i, Hyp P₀ (S i) (L u i) r (B i)) →
    (∀ i, r ≤ r₀ i) → (∀ i, 1 ≤ B i) → 1 ≤ M →
    (∀ x ∈ X, A.safe E x) →
    (∀ i, ∀ x ∈ X, away P₀ (S i) (4*r) (A.z i x)) →
    (∀ i, (M+1)*d₀ i ≤ D) →
    (∀ i, (terms (S i) M).card * (C i * B i * h i *
      (max 1 ((Fintype.card (Unit × P K) : ℝ)*b i*d₀ i))^M) ≤ H) →
    (∀ i, C i * B i ≤ U) →
    (∀ u i (x : X), ‖L u i (A.z i x)‖ ≤ U) ∧
    ∀ u i, ∃ q : MvPolynomial (Unit × P K) ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ x : X, ‖eval (A.chart E x) q - L u i (A.z i x)‖ ≤ U * (1/2 : ℝ)^M := by
  choose C r₀ d₀ b h ht using fun i => chartPoly (d := d) (fw i) (ha i)
  refine ⟨C,r₀,d₀,b,h,fun i =>
    ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩,?_⟩
  intro ι A X L r B M D H U hL hr hB hM hs haw hd hm hu
  constructor
  · intro u i x
    have hz : away P₀ (S i) r (A.z i x) :=
      fun a hj k => le_trans (by linarith [(hL u i).small.1] : r ≤ 4*r)
        (haw i x x.property a hj k)
    exact ((hL u i).bound _ hz).trans
      ((le_mul_of_one_le_left (zero_le_one.trans (hB i)) (ht i).1).trans (hu i))
  · intro u i
    exact (ht i).2.2.2.2 A X (L u i) r (B i) M D H _ (hL u i) (hr i) (hB i) hM
      (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2)
      (haw i) (hd i) (hm i) (mul_le_mul_of_nonneg_right (hu i) (by positivity))

#print axioms chartFamily
end
end Q484.Height.FW
