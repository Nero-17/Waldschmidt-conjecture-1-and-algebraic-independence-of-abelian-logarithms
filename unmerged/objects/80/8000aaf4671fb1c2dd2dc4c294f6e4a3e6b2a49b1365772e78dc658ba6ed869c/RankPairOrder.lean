import Q484.Height.PairGrid
import Q484.HeightFull.Coordinates

namespace Q484.Height

variable {I : Type} [LinearOrder I] {K L F W : Type*}
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

noncomputable def rankPairEntries (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (z : Sym2 I) : F :=
  B (e ((pairIndexEquiv I).symm z).val.1) (e ((pairIndexEquiv I).symm z).val.2)

theorem rankPairEntries_mk (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (hs : ∀ i j, B (e i) (e j) = B (e j) (e i)) (i j : I) :
    B (e i) (e j) = rankPairEntries e B s(i,j) := by
  have he : s(((pairIndexEquiv I).symm s(i,j)).val.1,
      ((pairIndexEquiv I).symm s(i,j)).val.2) = s(i,j) :=
    (pairIndexEquiv I).apply_symm_apply _
  unfold rankPairEntries
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂]
    exact hs i j

theorem rankPairOrder (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z : PairIndex I => algebraMap F L (B (e z.val.1) (e z.val.2))))) :
    AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z => algebraMap F L (rankPairEntries e B z))) := by
  let σ := Equiv.sumCongr (Equiv.refl I) (pairIndexEquiv I).symm
  have h : Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z => algebraMap F L (rankPairEntries e B z)) =
      (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z : PairIndex I => algebraMap F L (B (e z.val.1) (e z.val.2)))) ∘ σ := by
    funext a
    cases a <;> rfl
  rw [h]
  exact hi.comp σ σ.injective

end Q484.Height
