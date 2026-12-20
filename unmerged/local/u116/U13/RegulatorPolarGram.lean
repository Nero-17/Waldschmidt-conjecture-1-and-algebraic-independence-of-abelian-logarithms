import Q484.Unnumbered20.LatticeActualNext
import Q484.Height.Lattice
import Q484.HeightFull.RankRegulatorStatement

namespace Q484.Height
open scoped TensorProduct

theorem regulator_polar_gram_image {p : ℕ} [Fact p.Prime]
    {I J G L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] [Field L] [Algebra ℚ_[p] L]
    (P : I → G) (h : G → ℚ_[p])
    (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (hb : ∀ x y, B ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) ((1 : ℚ_[p]) ⊗ₜ[ℤ] y) = heightPolar h x y)
    (C : LinearMap.BilinForm L (I → L))
    (hc : ∀ i j, C (Pi.single i 1) (Pi.single j 1) =
      algebraMap ℚ_[p] L (heightPolar h (P i) (P j)))
    (x : J → I → ℚ_[p]) :
    let v := fun j => ∑ i, x j i • ((1 : ℚ_[p]) ⊗ₜ[ℤ] P i)
    let w := fun j i => algebraMap ℚ_[p] L (x j i)
    let M := Matrix.of fun j k => B (v j) (v k)
    let N := Matrix.of fun j k => C (w j) (w k)
    N = M.map (algebraMap ℚ_[p] L) ∧
      ∃ (q : ℚ) (u : ℤ_[p]ˣ), M.det = ((u : ℤ_[p]) : ℚ_[p]) * q ∧
        N.det = algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * q) := by
  intro v w M N
  have hw (j : J) : w j = ∑ i, w j i • (Pi.single i 1 : I → L) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have he : N = M.map (algebraMap ℚ_[p] L) := by
    ext j k
    change C (w j) (w k) = algebraMap ℚ_[p] L (B (v j) (v k))
    rw [hw j, hw k]
    simp only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hc, hb, map_mul, w]
  obtain ⟨q,u,hu⟩ := padic_unit_class_rational M.det
  refine ⟨he,q,u,hu,?_⟩
  rw [he, ← hu]
  exact ((algebraMap ℚ_[p] L).map_det M).symm

#print axioms regulator_polar_gram_image
end Q484.Height

open scoped TensorProduct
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

theorem actual_integral_regulator_polar {G : Type} [AddCommGroup G]
    (P : Option I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (B : LinearMap.BilinForm L (Option I → L))
    (H₀ : G → ℚ_[p])
    (D : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (hd : ∀ x y, D ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) ((1 : ℚ_[p]) ⊗ₜ[ℤ] y) = heightPolar H₀ x y)
    (h : Sym2 (Option I) → L)
    (table : ∀ i j, h s(i,j) = algebraMap ℚ_[p] L (heightPolar H₀ (P i) (P j)))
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
        let v := fun j => ∑ i, algebraMap ℤ_[p] ℚ_[p] ((e j).val.1 i) •
          ((1 : ℚ_[p]) ⊗ₜ[ℤ] P i)
        let M := Matrix.of fun i j => D (v i) (v j)
        Transcendental (IntermediateField.adjoin K (Set.range q))
          (algebraMap ℚ_[p] L M.det) ∧
          ∃ (r : ℚ) (u : ℤ_[p]ˣ), M.det = ((u : ℤ_[p]) : ℚ_[p]) * r := by
  intro φ q hp hg lift
  obtain ⟨hi,e,ht⟩ := actual_integral_regulator_next P actualPoint H finite localLog chart
    j hj primary ι cont dense projection log comm B h entries t g a b ha U hp hg
  refine ⟨hi,e,?_⟩
  intro v M
  obtain ⟨he,r,u,hr,_⟩ := regulator_polar_gram_image P H₀ D hd B
    (fun i j => (entries i j).trans (table i j))
    (fun j i => algebraMap ℤ_[p] ℚ_[p] ((e j).val.1 i))
  refine ⟨?_,r,u,hr⟩
  rw [RingHom.map_det]
  change (Matrix.of fun i j => B (lift (e i)) (lift (e j))) =
    M.map (algebraMap ℚ_[p] L) at he
  change Transcendental (IntermediateField.adjoin K (Set.range q)) (Matrix.of fun i j => B (lift (e i)) (lift (e j))).det at ht
  rw [he] at ht
  exact ht

#print axioms actual_integral_regulator_polar
end Q484.Height

