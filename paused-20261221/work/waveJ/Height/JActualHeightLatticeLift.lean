import RegulatorUnitImage
namespace Q484.Height

theorem actualProjectedLift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Type*} (L : Submodule R M) (p : R) (a : ℕ)
    (cover : ∀ z : M, p ^ a • z ∈ L)
    (b : Module.Basis I R L) (x : I → M)
    (approximation : ∀ i, ∃ z : M, x i - (b i : M) = p ^ (a + 1) • z) :
    ∃ w : I → L, ∀ i, ((b i + p • w i : L) : M) = x i := by
  choose z hz using approximation
  refine ⟨fun i => ⟨p ^ a • z i, cover _⟩, ?_⟩
  intro i
  change (b i : M) + p • (p ^ a • z i) = x i
  rw [← mul_smul, ← pow_succ', ← hz i, add_comm, sub_add_cancel]

theorem actualProjectedDet {R M k : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Field k] {I : Type*} [Fintype I] [DecidableEq I]
    (L : Submodule R M) (p : R) (a : ℕ)
    (cover : ∀ z : M, p ^ a • z ∈ L)
    (b : Module.Basis I R L) (x : I → M)
    (approximation : ∀ i, ∃ z : M, x i - (b i : M) = p ^ (a + 1) • z)
    (ρ : R →+* k) (hp : ρ p = 0) :
    ∃ y : I → L, (∀ i, (y i : M) = x i) ∧
      ρ (Matrix.of (fun i j => b.repr (y j) i)).det = 1 := by
  obtain ⟨w, hw⟩ := actualProjectedLift L p a cover b x approximation
  refine ⟨fun j => b j + p • w j, hw, ?_⟩
  let D := Matrix.of (fun i j => b.repr (b j + p • w j) i)
  have hD : D.map ρ = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp]
    · simp [D, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp,
        Finsupp.single_apply, Matrix.one_apply, h, Ne.symm h]
  exact (ρ.map_det D).trans (show (D.map ρ).det = 1 by rw [hD, Matrix.det_one])

end Q484.Height
