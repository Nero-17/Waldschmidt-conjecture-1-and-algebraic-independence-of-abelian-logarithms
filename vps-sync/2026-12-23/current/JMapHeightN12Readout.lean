import Q484.Criterion.Adjugate
namespace Q484.Criterion

theorem n12Readout {ι F V J : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    [AddCommGroup V] [Module F V] (k : ℕ) (purePower : (ι → F) → V)
    (K : J → Matrix ι ι F) (D : Matrix ι ι F) (e : ι → F)
    (f : J → F) (z a : J) (hz : (K z).det = 1) (hf : f z = 0)
    (L : J → V →ₗ[F] V)
    (degree : ∀ (c : F) (x : ι → F), purePower (c • x) = c ^ k • purePower x)
    (action : ∀ j x, L j (purePower x) = purePower (D.mulVec ((K j).mulVec x))) :
    let H := fun j => polyH k purePower (K j) (K a) e (f j) (f a)
    H z = purePower e ∧
    (∀ j, L j (H j) = (K j).det ^ k • (purePower (D.mulVec ((K j).mulVec e)) -
      (f j / f a) • purePower (D.mulVec ((K a).mulVec e)))) ∧
    (∀ j, 0 < k → (K j).det = 0 → L j (H j) = 0) := by
  intro H
  have readout := fun j => polyH_transformed k purePower D (K j) (K a) e (f j) (f a)
    (L j) degree (action j)
  refine ⟨polyH_true k purePower (K z) (K a) e (f z) (f a) hz hf,readout,?_⟩
  intro j hk hdet
  exact (readout j).trans (by rw [hdet, zero_pow hk.ne', zero_smul])
#print axioms n12Readout
end Q484.Criterion
