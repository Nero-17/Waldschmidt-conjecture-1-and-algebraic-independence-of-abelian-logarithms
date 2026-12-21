import JActualTower1615Derivation
import JActualTower1610Motion
import Q484.Curve.DerivativeCompare
namespace Q484.Curve.Tower1610
open Module
universe u
variable {F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K] [CharZero F]

private theorem compareOnCurve (δ : Derivation F L L) (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1) (z : K) :
    δ (algebraMap K L z) = δ (algebraMap K L t) * algebraMap K L (D z) := by
  let d : Derivation F K L := Derivation.mk'
    (δ.toLinearMap.comp (IsScalarTower.toAlgHom F K L).toLinearMap) (by
      intro x y
      change δ (algebraMap K L (x*y)) =
        x • δ (algebraMap K L y) + y • δ (algebraMap K L x)
      rw [map_mul, δ.leibniz, Algebra.smul_def x, Algebra.smul_def y]
      rfl)
  exact curve_derivative_compare hk D d t ht z

set_option maxHeartbeats 1200000 in
theorem graphIncidence {ι : Type*} [Fintype ι] (r a : ι → ℕ)
    (S : ∀ i, Submodule L (Fin (r i) → L))
    (ρ : ι → Type*) (b : ∀ i, Basis (ρ i) L (S i))
    (M : ∀ i, Matrix (Fin (r i)) (Fin (a i - r i)) L)
    (generic : AlgebraicIndependent F (fun z : Σ i, Fin (r i) × Fin (a i - r i) =>
      M z.1 z.2.1 z.2.2))
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : K) (ht : D t = 1)
    (x : ∀ i, ρ i → Fin (r i) → K) (y : ∀ i, ρ i → Fin (a i - r i) → K)
    (hx : ∀ i k p, (b i k).val p = algebraMap K L (x i k p))
    (hy : ∀ i k j, algebraMap K L (y i k j) =
      ∑ p, algebraMap K L (x i k p) * M i p j) :
    (∑ i, finrank L (S i) * (a i - r i)) ≤ 1 := by
  classical
  let motion : ∀ i, S i →ₗ[L] (Fin (a i - r i) → L) := fun i =>
    (b i).constr L (fun k j => algebraMap K L (D (y i k j)) -
      ∑ p, algebraMap K L (D (x i k p)) * M i p j)
  apply tangentBound r a S motion
  intro f
  obtain ⟨δ,hδ⟩ := tower1615Derivation generic
    (fun z => f z.1 (Pi.single z.2.1 1) z.2.2)
  refine ⟨δ (algebraMap K L t), ?_⟩
  intro i
  apply (b i).ext
  intro k
  change f i (b i k).val = δ (algebraMap K L t) • motion i (b i k)
  unfold motion
  rw [Basis.constr_basis]
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  have hexp : (b i k).val = ∑ p, algebraMap K L (x i k p) •
      (Pi.single p 1 : Fin (r i) → L) := by
    funext p
    simp [hx, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  rw [hexp, map_sum, Finset.sum_apply]
  have eqn := congrArg δ (hy i k j)
  rw [map_sum, compareOnCurve δ hk D t ht] at eqn
  rw [mul_sub, Finset.mul_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, eqn]
  apply Finset.sum_congr rfl
  intro p _
  have hd : δ (M i p j) = f i (Pi.single p 1) j := hδ ⟨i,p,j⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul, δ.leibniz, hd,
    compareOnCurve δ hk D t ht (x i k p), smul_eq_mul, smul_eq_mul]
  ring

#print axioms graphIncidence
end Q484.Curve.Tower1610
