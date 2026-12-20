import Q484.HeightFull.CompletedRegulator
import Q484.HeightFull.RankFineActual
import Q484.HeightFull.RankFineTorsion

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

theorem actual_integral_regulator_next {G : Type} [AddCommGroup G]
    (P : Option I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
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
  let φ := rankFineActual P actualPoint ι (rankFineTorsion (ι.comp j) primary)
  have ht : ∀ t, φ (0,t) = ι (j t) := by
    intro t
    exact rankFineActual_torsion P actualPoint ι (rankFineTorsion (ι.comp j) primary) t
  have r := completed_regulator_of_pair_grids φ H finite localLog chart j hj primary ι cont dense
    projection log comm ht B h entries t g a b ha U
  have eq : (fun i : Option I => algebraMap ℚ_[p] L (log (φ (Pi.single i 1,0)))) =
      (fun i => algebraMap ℚ_[p] L (localLog (actualPoint (P i)))) := by
    funext i
    rw [show φ (Pi.single i 1,0) = ι (actualPoint (P i)) from
      rankFineActual_free P actualPoint ι (rankFineTorsion (ι.comp j) primary) i, comm]
  intro φ₀
  
  rw [← eq]
  exact r

#print axioms actual_integral_regulator_next
end Q484.Height
