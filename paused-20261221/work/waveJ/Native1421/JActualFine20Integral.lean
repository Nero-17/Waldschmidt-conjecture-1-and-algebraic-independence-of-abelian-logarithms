import Q484.HeightFull.RankFineMap
namespace Q484.Height
open Module
variable {p : ℕ} [Fact p.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℤ_[p] V] [Module ℤ_[p] W]

private theorem fine20DetOfRows {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ_[p])
    (h : ∀ c : I → ℚ_[p], (∀ j, ∑ i, c i * A i j = 0) → ∀ i, c i = 0) :
    A.det ≠ 0 := by
  let f : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := by
        intro c d
        funext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        funext j
        simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective f := by
    intro c d hcd
    have hz : f (c - d) = 0 := by rw [map_sub, hcd, sub_self]
    exact sub_eq_zero.mp (funext (h (c - d) (fun j => congrFun hz j)))
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  choose B hB using fun i => hsurj ((1 : Matrix I I ℚ_[p]) i)
  have hleft : Matrix.of B * A = 1 := by
    ext i j
    change (∑ k, B i k * A k j) = (1 : Matrix I I ℚ_[p]) i j
    exact congrFun (hB i) j
  have hdet := congrArg Matrix.det hleft
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro ha
  rw [ha, mul_zero] at hdet
  exact zero_ne_one hdet

theorem fine20IntegralRegulator (φ : V →ₗ[ℤ_[p]] W)
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] ℚ_[p])
    (hker : ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) :
    (∀ a : ℤ_[p], a ≠ 0 → ∀ x : LinearMap.ker φ, a • x = 0 → x = 0) ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (b : Basis I ℤ_[p] (LinearMap.ker φ)),
      (Matrix.of fun i j => B (b i).val (b j).val).det ≠ 0 := by
  constructor
  · intro a ha x hx
    apply hker
    intro y
    have hz : B (a • x.val) y.val = 0 := by
      change B (a • x : LinearMap.ker φ).val y.val = 0
      rw [hx]
      simp
    rw [map_smul, LinearMap.smul_apply, Algebra.smul_def] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr ha)
  intro I _ _ b
  apply fine20DetOfRows
  intro c hrow
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p]) Finset.univ c
  have h (i : I) : ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = a.val • c i :=
    ha i (Finset.mem_univ _)
  choose z hz using h
  let inclusion := (LinearMap.ker φ).subtype
  have hpair (j : I) : B (inclusion (∑ i, z i • b i)) (inclusion (b j)) = 0 := by
    have hh : ∑ i, c i * B (inclusion (b i)) (inclusion (b j)) = 0 := hrow j
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Algebra.smul_def, hz, mul_assoc, ← Finset.mul_sum, hh, mul_zero]
  have hx : (∑ i, z i • b i) = 0 := by
    apply hker
    intro y
    let row := (B (inclusion (∑ i, z i • b i))).comp inclusion
    have hzero : row = 0 := b.ext (fun j => hpair j)
    change row y = 0
    rw [hzero]
    rfl
  have hz0 : ∀ i, z i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent z hx
  intro i
  have hi := hz i
  rw [hz0 i, map_zero, Algebra.smul_def] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
      (nonZeroDivisors.ne_zero a.property))
end Q484.Height
