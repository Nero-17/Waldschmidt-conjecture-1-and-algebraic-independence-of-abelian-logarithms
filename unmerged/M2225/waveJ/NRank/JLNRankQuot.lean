import JKKill

namespace Q484.Height
open Q484.Crystal

variable {p : ℕ} [Fact p.Prime] {I T Y K L : Type}
  [Fintype I] [DecidableEq I] [LinearOrder (Option I)] [Nonempty I]
  [AddCommGroup T] [Module ℤ_[p] T] [Finite T] [AddCommGroup Y] [Module ℤ_[p] Y]
  [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]
  [Algebra.IsAlgebraic ℚ K] [IsScalarTower ℚ K L]
  [Fintype (Col (Option I) (PairIndex (Option I)))]
  [DecidableEq (Col (Option I) (PairIndex (Option I)))]

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]

theorem actual_integral_regulator_completion {G : Type} [AddCommGroup G]
    (P : Option I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (families : AddSubgroup (∀ n : ℕ, X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range))
    (model : Y ≃+ families)
    (diagonal : ∀ x n, (model (ι x)).val n = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (B : LinearMap.BilinForm L (Option I → L))
    (h : Sym2 (Option I) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (t : Option I → L) (g : PairIndex (Option I) → L) (a b : K) (ha : a ≠ 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let φ := rankFineActual P actualPoint ι (rankFineTorsion (ι.comp j) primary)
    let q := fun i => algebraMap ℚ_[p] L (localLog (actualPoint (P i)))
    (∀ z : PairIndex (Option I), algebraMap K L (a^2) * h (pairIndexEquiv (Option I) z) =
      g z - t z.val.1 * (algebraMap K L a * q z.val.2) -
      algebraMap K L b * (algebraMap K L a * q z.val.1) * (algebraMap K L a * q z.val.2)) →
    HasMarkedGrids U (Sum.elim (fun z : Option I × Fin 2 =>
      if z.2 = 0 then algebraMap K L a * q z.1 else t z.1) g) →
    let lift := fun z : LinearMap.ker φ => fun i =>
      algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (z.val.1 i))
    AlgebraicIndependent K (Sum.elim q h) ∧
      ∃ e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        Transcendental (IntermediateField.adjoin K (Set.range q))
          (Matrix.of fun i j => B (lift (e i)) (lift (e j))).det := by
  have projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x := by
    intro n
    let coord : families →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range :=
      { toFun := fun y => y.val n
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact ⟨coord.comp model.toAddMonoidHom, fun x => diagonal x n⟩
  exact actual_integral_regulator_next P actualPoint H finite localLog chart j hj primary
    ι cont dense projection log comm B h entries t g a b ha U

#print axioms actual_integral_regulator_completion
end Q484.Height
