import Q484.MixedFull.TrueProductBound
namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000

theorem chosenRowClose {F G U T Ω S : Type} [Fintype U] [Fintype T] [Field F]
    {d J : ℕ} (places : Finset S) (K : ↥places → Type)
    [∀ v, NormedField (K v)] [∀ v, CompleteSpace (K v)] [∀ v, CharZero (K v)]
    [∀ v, IsUltrametricDist (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, U ⊕ T → K v) (shift : S → Equiv.Perm G)
    (a : Ω → G → (Fin d → ℕ) → F) (P : Ω → G → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    {p N cut : ℕ} (prime : p.Prime) (hN : ¬p ∣ N)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hpv : ∀ v, ‖(p : K v)‖ = (p:ℝ)⁻¹) (hrad : r^(p-1) ≤ (p:ℝ)⁻¹)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : G → ℕ)
    (ζ y₀ : G → T → Fˣ) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : F) =
      NormedSpace.exp (((row (shift v.val y) : K v) / N) * point v (.inr i)) *
        embed v (ζ (shift v.val y) i : F))
    (χ : Ω → T → ℤ) (t : Fin d) (weights : Ω → Fin d → ℤ)
    (except : ↥places → Ω → Finset G)
    {A B ε scale : ℝ} (hscale : 0 ≤ scale) (hBr : 1 ≤ B*r) (hc : J ≤ cut) (hB : 1 ≤ B)
    (herr : max (ε*B^J) (A*((1/2:ℝ)^(cut+1)*B^J)) ≤ (2:ℝ)^(-40*scale)) :
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let w := fun u i => (weights u i : F)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u)
    let Q := fun u y => correctedTorusJet U (row y) N (ζ y) (χ u) t (markedWeight U (χ u) t (w u)) cut
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    ∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (jetConvolution (a u y) (b u y) j) -
        φ v (jetConvolution (P u (shift v.val y)) (Q u (shift v.val y)) j)‖ ≤ (2:ℝ)^(-40*scale) ∧
      ‖embed v (jetConvolution (a u y) (b u y) j)‖ ≤ max 1 (A*B^J) := by
  intro φ w b Q ha v u y hgood j hj
  have pn : (1:ℝ) < p := by exact_mod_cast prime.one_lt
  letI : NontriviallyNormedField (K v) :=
    { (inferInstance : NormedField (K v)) with non_trivial := ⟨(p : K v)⁻¹, by
        rw [norm_inv,hpv,inv_inv]; exact pn⟩ }
  have small (i : Fin d → ℕ) (hi : i ≤ j) : (∑ t, i t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => hi t)).trans hj
  have hb (i : Fin d → ℕ) (hi : i ≤ j) :
      ‖embed v (b u y i) - φ v (Q u (shift v.val y) i)‖ ≤ (1/2:ℝ)^(cut+1)*B^J ∧
      ‖embed v (b u y i)‖ ≤ B^J := by
    have h := integerTorusClose (embed v) prime ((hpv v).trans_lt (inv_lt_one_of_one_lt₀ pn))
      hr hr1 (hrad.trans_eq (hpv v).symm) (fun i => point v (.inl i)) (fun i => point v (.inr i))
      (hu v) (χ u) hN (row (shift v.val y)) (ζ (shift v.val y)) (hζ _) (y₀ y) (hy v y)
      t (weights u) i (small i hi) hc hB hBr
    rw [show Sum.elim (fun i => point v (.inl i)) (fun i => point v (.inr i)) = point v by
      funext z; cases z <;> rfl] at h
    exact h
  have hleft i hi := ha v u y hgood i (small i hi)
  refine ⟨(jetConvolution_close (embed v) (φ v) _ _ _ _ hleft hb).trans herr,?_⟩
  simp only [jetConvolution,map_sum,map_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_le_one.trans (le_max_left _ _))
  intro i hi
  obtain ⟨h₁,h₂⟩ := hleft (j-i) (fun l => Nat.sub_le _ _)
  have hsum := IsUltrametricDist.norm_add_le_max
    (embed v (a u y (j-i)) - φ v (P u (shift v.val y) (j-i))) (φ v (P u (shift v.val y) (j-i)))
  rw [sub_add_cancel] at hsum
  rw [norm_mul]
  refine (mul_le_mul (hsum.trans (max_le_max h₁ h₂)) (hb i (Finset.mem_Iic.mp hi)).2
    (norm_nonneg _) ((norm_nonneg _).trans (h₂.trans (le_max_right _ _)))).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg (zero_le_one.trans hB) J)]
  exact max_le_max ((le_max_left _ _).trans (herr.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))) le_rfl
#print axioms chosenRowClose
end Q484.HeightGrid
