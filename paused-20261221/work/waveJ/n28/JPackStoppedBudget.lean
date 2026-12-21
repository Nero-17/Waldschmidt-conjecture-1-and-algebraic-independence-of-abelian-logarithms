import Q484.CrystalFull.ManyLattice
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)


theorem stopped_of_tensor_coefficients
    {h : ℕ} (R : Form σ h) (z : σ → Fin 5 → ℤ) (P : Nat.Primes → Prop)
    {J D : Type} (F : Frame ℂ) (hF : F.det ≠ 0)
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (initial : pairColumn h F (fun _ : σ => F) ∈
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (kill : ∀ j, R (fun i => (v j i : ℂ)) = 0)
    (eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
      ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, P ⟨r,prime r hr⟩)
    (stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
      ∃ c : J →₀ ZMod r, ∀ i, tateTensor d ⟨r,prime r hr⟩ g
        (fun l => (v j l : ZMod r)) i = ∑ t ∈ c.support, c t * (v t i : ZMod r))
    (A B C : ℤ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ t i, |a t i| ≤ A) (hv : ∀ j l, |v j l| ≤ B)
    (hM : ∀ (s : σ) (i l : Words σ h),
      |wordBlock (R := ℤ) (h := h) (oneFactor s (intWord (z s))) i l| ≤ C)
    (budget : (Fintype.card (Words σ h) : ℤ)^2 * A * B * C < 2 ^ S.card) :
    Nonempty (StoppedLattice d P h R z) := by
  refine ⟨⟨J,D,F,hF,v,a,initial,kill,eqs,S,prime,good,?_,?_⟩⟩
  · intro r hr g j
    obtain ⟨c,hc⟩ := stable r hr g j
    rw [← Finsupp.range_linearCombination]
    refine ⟨c,?_⟩
    funext i
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] using (hc i).symm
  · intro s t j
    let M := wordBlock (R := ℤ) (h := h) (oneFactor s (intWord (z s)))
    have inner (i : Words σ h) :
        |∑ l, M i l * v j l| ≤ (Fintype.card (Words σ h) : ℤ) * (C * B) := by
      calc
        _ ≤ ∑ l, |M i l * v j l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Words σ h, C * B := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          exact mul_le_mul (hM s i l) (hv j l) (abs_nonneg _) hC
        _ = _ := by simp [nsmul_eq_mul]
    apply lt_of_le_of_lt _ budget
    calc
      _ ≤ ∑ i, |a t i * ∑ l, M i l * v j l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Words σ h, A * ((Fintype.card (Words σ h) : ℤ) * (C * B)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (ha t i) (inner i) (abs_nonneg _) hA
      _ = _ := by simp [nsmul_eq_mul]; ring
end
end Q484.CrystalFull
