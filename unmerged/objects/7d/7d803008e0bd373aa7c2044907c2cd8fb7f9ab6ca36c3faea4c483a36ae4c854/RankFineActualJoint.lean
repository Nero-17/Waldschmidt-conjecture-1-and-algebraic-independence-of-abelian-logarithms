import Q484.HeightFull.RankFineKernelPair
import Q484.HeightFull.RankFineKernelCoordinates
import Q484.HeightFull.RankFineActual
import Q484.HeightFull.RankFineTorsion
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {I X T Y G : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [AddCommGroup G]
  [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup Y] [Module ℤ_[p] Y]

variable [TopologicalSpace X] [CompactSpace X] [Finite T] [TopologicalSpace Y] [T2Space Y]

theorem rankFineActualJoint {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
    (P : Option I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (q : G →+ ℚ_[p]) (hq : q = localLog.comp actualPoint)
    (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])) (h : Sym2 (Option I) → ℚ_[p])
    (entries : ∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q (P i)))
      (fun z => algebraMap ℚ_[p] L (h z)))) :
    let φ := rankFineActual P actualPoint ι (rankFineTorsion (ι.comp j) primary)
    let J := rankFineMap p (Option I) T
    ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J x.val) (J y.val) = 0) → x = 0 := by
  let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
    ∑ i, localLog (actualPoint (P i)) • LinearMap.proj i
  have hf (i : Option I) : f (Pi.single i 1) = q (P i) := by
    cases i <;> simp [f, LinearMap.sum_apply, Pi.single_apply, hq]
  have hn := rankFineKernelCoordinates (K := K) (L := L) B f h entries
    (by simpa only [hf] using hi)
  exact (rankFineActual_kernel P actualPoint H finite localLog chart j hj primary ι cont dense
    projection log comm (rankFineTorsion (ι.comp j) primary) (fun _ => rfl)).2 B hn.2.1

theorem rankFineActualLow [Subsingleton I]
    (P : I → G) (actualPoint : G →+ X)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (hn : ∀ i, localLog (actualPoint (P i)) ≠ 0) :
    let φ := rankFineActual P actualPoint ι (rankFineTorsion (ι.comp j) primary)
    let J := rankFineMap p I T
    LinearMap.ker φ = ⊥ ∧ ∀ (B : LinearMap.BilinForm ℚ_[p] (I → ℚ_[p]))
      (e : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (J (e i).val) (J (e k).val)).det = 1 := by
  intro φ J
  obtain ⟨_,_,injT⟩ := local_completion_chart H finite localLog chart j hj primary ι cont dense
    projection log.toAddMonoidHom comm
  have inj : ∀ x, φ x = 0 → J x = 0 → x = 0 := by
    rintro ⟨x,t⟩ hφ hx
    have hz : x = 0 := (rankFineMap_zero_iff p I T (x,t)).mp hx
    subst x
    have ht : t = 0 := injT (by simpa only [φ, rankFineActual_torsion, rankFineTorsion_apply,
      AddMonoidHom.comp_apply, map_zero] using hφ)
    subst t
    rfl
  let f : (I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
    ∑ i, localLog (actualPoint (P i)) • LinearMap.proj i
  refine rankFineKernelTrivial J φ log f ?_ inj (rankFineKernelLow (Pi.basisFun ℚ_[p] I) f ?_)
  · rintro ⟨x,t⟩
    have ht : log (φ (0,t)) = 0 := by
      obtain ⟨b,hb⟩ := primary t
      have h : p^b • log (φ (0,t)) = 0 := by
        rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, hb]
        change log (φ 0) = 0
        simp
      rw [nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    have he : (x,t) = (∑ i : I, x i • ((Pi.single i 1,0) : ((I → ℤ_[p]) × T))) + (0,t) := by
      apply Prod.ext
      · funext i
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    change f (J (x,t)) = log (φ (x,t))
    conv => rhs; rw [he, map_add, map_add, ht, add_zero, map_sum, map_sum]
    simp only [f, J, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, rankFineMap_apply, map_smul, φ, rankFineActual_free, comm, Algebra.smul_def]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro i
    simpa [f, LinearMap.sum_apply, Pi.single_apply, Pi.basisFun_apply] using hn i

#print axioms rankFineActualJoint
#print axioms rankFineActualLow
end Q484.Height

