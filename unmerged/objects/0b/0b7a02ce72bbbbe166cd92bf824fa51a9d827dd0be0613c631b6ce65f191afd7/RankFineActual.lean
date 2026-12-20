import Q484.HeightFull.RankFineCompletion

namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {I X T Y G : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [AddCommGroup G]
  [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup Y] [Module ℤ_[p] Y]

noncomputable def rankFineActual (P : I → G) (actualPoint : G →+ X)
    (ι : X →+ Y) (τ : T →ₗ[ℤ_[p]] Y) : ((I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y :=
  (∑ i, (LinearMap.proj i : (I → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]).smulRight
    (ι (actualPoint (P i)))).comp (LinearMap.fst _ _ _) + τ.comp (LinearMap.snd _ _ _)

theorem rankFineActual_free (P : I → G) (actualPoint : G →+ X)
    (ι : X →+ Y) (τ : T →ₗ[ℤ_[p]] Y) (i : I) :
    rankFineActual P actualPoint ι τ (Pi.single i 1,0) = ι (actualPoint (P i)) := by
  simp [rankFineActual, LinearMap.sum_apply, Pi.single_apply, ite_smul]

theorem rankFineActual_torsion (P : I → G) (actualPoint : G →+ X)
    (ι : X →+ Y) (τ : T →ₗ[ℤ_[p]] Y) (t : T) :
    rankFineActual P actualPoint ι τ (0,t) = τ t := by
  simp [rankFineActual]

variable [TopologicalSpace X] [CompactSpace X] [Finite T] [TopologicalSpace Y] [T2Space Y]

theorem rankFineActual_kernel
    (P : Option I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (τ : T →ₗ[ℤ_[p]] Y) (torsion : ∀ t, τ t = ι (j t)) :
    let φ := rankFineActual P actualPoint ι τ
    let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
      ∑ i, localLog (actualPoint (P i)) • LinearMap.proj i
    let J := rankFineMap p (Option I) T
    Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => J z.val) = LinearMap.ker f ∧
    ∀ (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])), (B.restrict (LinearMap.ker f)).Nondegenerate →
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J x.val) (J y.val) = 0) → x = 0 := by
  intro φ f J
  have h := rankFineCompletion (rankFineActual P actualPoint ι τ) H finite localLog chart j hj
    primary ι cont dense projection log comm (fun t => (rankFineActual_torsion P actualPoint ι τ t).trans (torsion t))
  have ef : (∑ i, log (rankFineActual P actualPoint ι τ (Pi.single i 1,0)) •
      (LinearMap.proj i : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p])) = f := by
    simp only [f, rankFineActual_free, comm]
  dsimp only at h
  rw [ef] at h
  exact h

#print axioms rankFineActual_kernel
end Q484.Height


