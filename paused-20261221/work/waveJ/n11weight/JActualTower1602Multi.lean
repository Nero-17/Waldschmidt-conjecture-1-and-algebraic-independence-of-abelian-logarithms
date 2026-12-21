import JActualTower1558Pairing
namespace Q484.Curve
universe u
theorem tower1602Single {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    [FiniteDimensional F H] {n : ℕ} (hdim : Module.finrank F H = 1)
    (T : H →ₗ[F] (Fin n → F)) (hn : 2 ≤ n) : ¬ Function.Surjective T := by
  intro hs
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi, Fintype.card_fin, hdim] at hle
  omega

theorem tower1602Multi {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K]
    (r a : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (deficient : ∃ i, r i < a i)
    (pull : ∀ i, (Fin (a i) → F) →ₗ[F] K)
    {I : Type*} (ev : ι → I → K →ₗ[F] F)
    (sep : ∀ i, r i < a i → ∀ l : (Fin (a i) → F) →ₗ[F] F,
      (∀ y, l (fun p => ev i y (pull i (Pi.single p 1))) = 0) → l = 0)
    {E : Type*} [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (φ : K →ₐ[F] PowerSeries L) (f : PowerSeries L)
    (hs : PowerSeries.coeff 0 f ≠ 0) (hw : PowerSeries.coeff 1 (φ t) ≠ 0)
    (hconst : PowerSeries.constantCoeff.comp φ.toRingHom = algebraMap K L)
    (deriv : ∀ j p, PowerSeries.derivative (PowerSeries.mk (fun n => R j (c n) p)) =
      f * φ (pull j (Pi.single p 1))) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  let H := Submodule.span F (Set.range (fun z : ι × I => ev z.1 z.2))
  let T : ∀ i, H →ₗ[F] (Fin (a i) → F) := fun i =>
    { toFun := fun v p => v.val (pull i (Pi.single p 1))
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  refine tower1558Pairing (H := ↥H) r a e M h hk D t ht deficient pull T ?_
    (fun (_ : ι) (v : H) => v.val) (fun _ _ _ => rfl) V c hzero R hR φ f hs hw hconst ?_
  · intro i hi x
    change x ∈ LinearMap.range (T i)
    apply (detected_by_annihilators _ x).mp
    intro l hl
    have hz : l = 0 := by
      apply sep i hi l
      intro y
      let v : H := ⟨ev i y, Submodule.subset_span ⟨(i,y),rfl⟩⟩
      exact LinearMap.mem_ker.mp (hl (show T i v ∈ LinearMap.range (T i) from ⟨v,rfl⟩))
    rw [hz]
    rfl
  · intro j p n
    rw [← deriv j p, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      differentialCoeffs, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring

#print axioms tower1602Single
#print axioms tower1602Multi
end Q484.Curve
