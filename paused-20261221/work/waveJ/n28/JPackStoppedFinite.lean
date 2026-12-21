import JPackStoppedBudget
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)


theorem finite_of_tensor_coefficients
    {h : ℕ} (R : Form σ h) (z : σ → Fin 5 → ℤ)
    {J D : Type} (F : Frame ℂ) (hF : F.det ≠ 0)
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (initial : pairColumn h F (fun _ : σ => F) ∈
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (kill : ∀ j, R (fun i => (v j i : ℂ)) = 0)
    (eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
      ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, GoodPlace d ⟨r,prime r hr⟩)
    (stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
      ∃ c : J →₀ ZMod r, ∀ i, tateTensor d ⟨r,prime r hr⟩ g
        (fun l => (v j l : ZMod r)) i = ∑ t ∈ c.support, c t * (v t i : ZMod r))
    (A B C : ℤ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ t i, |a t i| ≤ A) (hv : ∀ j l, |v j l| ≤ B)
    (hM : ∀ (s : σ) (i l : Words σ h),
      |wordBlock (R := ℤ) (h := h) (oneFactor s (intWord (z s))) i l| ≤ C)
    (budget : (Fintype.card (Words σ h) : ℤ)^2 * A * B * C < 2 ^ S.card)

    {p : MvPolynomial (Empty ⊕ Slots σ) ℚ}
    (read : ∀ (U : Frame ℂ) (V : σ → Frame ℂ), U.det ≠ 0 →
      R (pairColumn h U V) =
        U.det ^ h * aeval (manyEntries Empty.elim (fun i => U⁻¹ * V i)) p) :
    Nonempty (ManyFiniteData σ p z) := by
  obtain ⟨M⟩ := stopped_of_tensor_coefficients d R z (GoodPlace d)
    F hF v a initial kill eqs S prime good stable A B C hA hC ha hv hM budget
  exact ⟨finite_of_lattice d read M⟩

end
end Q484.CrystalFull
