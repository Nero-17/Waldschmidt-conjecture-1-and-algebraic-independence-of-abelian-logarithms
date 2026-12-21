import JActualHeightLatticeLift
namespace Q484.Height
open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

theorem fine20UniformCover {R : Type} [CommRing R]
    (L : Submodule R (I → R)) (q : R)
    (h : ∀ i : I, ∃ a : ℕ, q ^ a • Pi.single i (1 : R) ∈ L) :
    ∃ a : ℕ, ∀ z : I → R, q ^ a • z ∈ L := by
  choose a ha using h
  refine ⟨∑ i, a i, ?_⟩
  intro z
  have hb (i : I) : q ^ (∑ j, a j) • (Pi.basisFun R I) i ∈ L := by
    have hi : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hm := L.smul_mem (q ^ ((∑ j, a j) - a i)) (ha i)
    rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hi] at hm
    simpa only [Pi.basisFun_apply] using hm
  rw [← (Pi.basisFun R I).sum_repr z, Finset.smul_sum]
  apply L.sum_mem
  intro i _
  rw [smul_comm]
  exact L.smul_mem _ (hb i)

theorem fine20IntegerDetNe {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (π : M →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (a : ℕ) (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ π.range)
    (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ)
    (hJ : ∀ i j, π (e j) i = (J i j : ℤ_[p])) : J.det ≠ 0 := by
  have lift (j : I) : ∃ z : M, π z = (p : ℤ_[p]) ^ a • Pi.single j 1 :=
    cover (Pi.single j 1)
  choose z hz using lift
  let C : Matrix I I ℤ_[p] := Matrix.of fun i j => e.repr (z j) i
  have prod : (Int.castRingHom ℤ_[p]).mapMatrix J * C =
      (p : ℤ_[p]) ^ a • (1 : Matrix I I ℤ_[p]) := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun x => π x i) (e.sum_repr (z j))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hJ, hz] at h
    rw [Matrix.mul_apply]
    change (∑ k, (J i k : ℤ_[p]) * e.repr (z j) k) = _
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa only [Pi.single_apply, mul_comm, eq_comm] using h
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd := congrArg Matrix.det prod
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← RingHom.map_det] at hd
  intro hj
  rw [hj, map_zero, zero_mul] at hd
  exact pow_ne_zero _ (pow_ne_zero a hp) hd.symm
end Q484.Height
