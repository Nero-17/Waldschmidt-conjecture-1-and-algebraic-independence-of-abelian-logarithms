import Q484.CrystalFull.ManyCurves

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

def manyStopOfRows {P : Nat.Primes → Prop} {h : ℕ} {R : Form σ h}
    {z : σ → Fin 5 → ℤ} {J D : Type} {F : Frame ℂ} (hF : F.det ≠ 0)
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
      ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (init : ∀ t, ∑ i, (a t i : ℂ) * pairColumn h F (fun _ : σ => F) i = 0)
    (kill : ∀ y : Words σ h → ℂ, (∀ t, ∑ i, (a t i : ℂ) * y i = 0) → R y = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, P ⟨r,prime r hr⟩)
    (lift : ∀ r ∈ S, ∀ y : Words σ h → ZMod r,
      (∀ t, ∑ i, (a t i : ZMod r) * y i = 0) →
      y ∈ Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))))
    (transport : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J) (t : D),
      ∑ i, (a t i : ZMod r) * tateTensor d ⟨r,prime r hr⟩ g
        (fun l => (v j l : ZMod r)) i = 0)
    (budget : ∀ s t j, (∑ i, |a t i| * ∑ l,
      |wordBlock (R := ℤ) (oneFactor s (intWord (z s))) i l * v j l|) <
      (2 : ℤ) ^ S.card) : StoppedLattice d P h R z where
  J := J
  D := D
  F := F
  hF := hF
  v := v
  a := a
  initial := (eqs _).mpr init
  kill := fun j => kill _ ((eqs _).mp
    (Submodule.subset_span ⟨j,rfl⟩))
  eqs := eqs
  S := S
  prime := prime
  good := good
  stable := fun r hr g j => lift r hr _ (transport r hr g j)
  small := by
    intro s t j
    apply lt_of_le_of_lt _ (budget s t j)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)

end
end Q484.CrystalFull
