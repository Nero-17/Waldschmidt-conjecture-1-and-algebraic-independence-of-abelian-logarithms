import Q484.HeightFull.RankFineCompletion
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {I X T Y : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup T] [Module ℤ_[p] T] [Finite T]
  [AddCommGroup Y] [Module ℤ_[p] Y] [TopologicalSpace Y] [T2Space Y]

theorem n20_local
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (torsion : ∀ t, φ (0,t) = ι (j t)) :
    let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
      ∑ i, log (φ (Pi.single i 1,0)) • LinearMap.proj i
    let J := rankFineMap p (Option I) T
    Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => J z.val) = LinearMap.ker f ∧
    (∀ a : ℤ_[p], a ≠ 0 → ∀ x : LinearMap.ker φ, a • x = 0 → x = 0) ∧
    ∀ (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])) (a b : ℚ_[p]),
      ∀ x y : LinearMap.ker φ,
        B (J x.val) (J y.val) + (a / b) * f (J x.val) * f (J y.val) =
          B (J x.val) (J y.val) := by
  intro f J
  have spanEq := (rankFineCompletion φ H finite localLog chart j hj primary ι cont dense
    projection log comm torsion).1
  refine ⟨spanEq,?_,?_⟩
  · intro a ha z hz
    obtain ⟨_,_,injT⟩ := local_completion_chart H finite localLog chart j hj primary ι cont dense
      projection log.toAddMonoidHom comm
    have hjz : J z.val = 0 := by
      have h : a • J z.val = 0 := by
        rw [← map_smul]
        have he : a • z.val = 0 := congrArg Subtype.val hz
        rw [he,map_zero]
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] a] at h
      exact (smul_eq_zero.mp h).resolve_left
        ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr ha)
    apply Subtype.ext
    have hφ := LinearMap.mem_ker.mp z.property
    change z.val = 0
    generalize z.val = w at hφ hjz ⊢
    rcases w with ⟨x,t⟩
    have hx : x = 0 := (rankFineMap_zero_iff p (Option I) T (x,t)).mp hjz
    subst x
    have ht : t = 0 := injT (by simpa only [torsion,map_zero] using hφ)
    subst t
    rfl
  · intro B a b x y
    have hx : J x.val ∈ LinearMap.ker f := by
      rw [← show Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => J z.val) =
        LinearMap.ker f from spanEq]
      exact Submodule.subset_span ⟨x,rfl⟩
    rw [LinearMap.mem_ker.mp hx, mul_zero, zero_mul, add_zero]
end Q484.Height
