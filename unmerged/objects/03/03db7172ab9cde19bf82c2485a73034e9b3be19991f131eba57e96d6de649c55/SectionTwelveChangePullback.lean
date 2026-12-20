import Q484.Curve.SectionTwelveChangeTotal

namespace Q484.Curve
open Module
noncomputable section
variable {F K V : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
    {c n a b : ℕ}

/-- A coordinate change before pullback induces the same change over the function field. -/
theorem sectionTwelveChangeEvaluate
    (φ : Module.Dual F V →ₗ[F] K)
    (X : Fin n → Fin a → Module.Dual F V) (Y : Fin n → Fin b → Module.Dual F V)
    (P : Matrix (Fin n) (Fin n) F) (Q : Matrix (Fin a) (Fin b) F)
    (h : ∀ x, Matrix.of (fun r j => Y r j x) = P * Matrix.of (fun r j => X r j x) * Q) :
    Matrix.of (fun r j => φ (Y r j)) =
      P.map (algebraMap F K) * Matrix.of (fun r j => φ (X r j)) * Q.map (algebraMap F K) := by
  ext r j
  have eq : Y r j = ∑ l, Q l j • ∑ t, P r t • X t l := by
    ext x
    have hx := congrArg (fun M : Matrix (Fin n) (Fin b) F => M r j) (h x)
    simp only [Matrix.of_apply, Matrix.mul_apply] at hx
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hx]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, eq, map_sum, map_smul,
    Algebra.smul_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 800000 in
theorem sectionTwelveChangePullback [IsAlgClosed F] [CharZero K]
    (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (X : Fin c × Fin n → Fin a → Module.Dual F V) (Y : Fin c × Fin n → Fin b → Module.Dual F V)
    (P : Matrix (Fin n) (Fin n) F) (Q : Matrix (Fin a) (Fin b) F)
    (R : Matrix (Fin b) (Fin a) F) (hp : IsUnit P) (hq : Q * R = 1)
    (h : ∀ i x, Matrix.of (fun r j => Y (i,r) j x) = P * Matrix.of (fun r j => X (i,r) j x) * Q) :
    finrank K (Submodule.span K (Set.range fun i j => pull (Y i j))) =
      finrank K (Submodule.span K (Set.range fun i j => pull (X i j))) := by
  rw [← sectionTwelveChangeRow hk δ u hu, ← sectionTwelveChangeRow hk δ u hu]
  let φ : Module.Dual F V →ₗ[F] K :=
    { toFun := fun f => pull f δ
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hP : IsUnit (P.map (algebraMap F K)) := by
    obtain ⟨w,rfl⟩ := hp
    refine ⟨⟨(↑w : Matrix (Fin n) (Fin n) F).map (algebraMap F K), (↑w⁻¹ : Matrix (Fin n) (Fin n) F).map (algebraMap F K), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.map_mul, Units.mul_inv]; simp
    · rw [← Matrix.map_mul, Units.inv_mul]; simp
  have hQ : Q.map (algebraMap F K) * R.map (algebraMap F K) = 1 := by
    rw [← Matrix.map_mul, hq]; simp
  apply sectionTwelveChangeCopies _ _ _ _ _ hP hQ
  intro i
  exact sectionTwelveChangeEvaluate φ (fun r => X (i,r)) (fun r => Y (i,r)) P Q (h i)

end
end Q484.Curve
