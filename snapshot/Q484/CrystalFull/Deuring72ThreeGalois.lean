import Q484.CrystalFull.Deuring72Galois
import Q484.CrystalFull.Deuring72ThreeDual

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra.IsAlgebraic K L] [Infinite L] [IsAlgClosed L]
  {E : WeierstrassCurve.Affine K} [(E.baseChange L).IsElliptic]
  {D : Fin 3 → WeierstrassCurve.Affine K} [∀ i, ((D i).baseChange L).IsElliptic]

theorem deuring72_three_galois (F : IntermediateField K L) [FiniteDimensional K F]
    (H : Fin 3 → AddSubgroup (Point (E.baseChange L)))
    (card : ∀ i, Nat.card (H i) = ((![1,5,14] : Fin 3 → ℕ) i)^2)
    (v : ∀ i, Point (E.baseChange L) ⧸ H i ≃+ Point ((D i).baseChange L))
    (rat : ∀ i, TraceRationalMap ((v i).toAddMonoidHom.comp (QuotientAddGroup.mk' (H i)))) :
    ∃ M : IntermediateField K L, F ≤ M ∧ FiniteDimensional K M ∧
      ∀ g : L ≃ₐ[K] L, (∀ a ∈ M, g a = a) →
      (∀ i (x : Point (E.baseChange L)), v i (QuotientAddGroup.mk (g • x)) =
        g • v i (QuotientAddGroup.mk x)) ∧
      ∀ N : ℕ, (∀ x : killedBy (25 * 196 * N) (Point (E.baseChange L)), g • x.val = x.val) →
        ∀ i, ∀ y : killedBy N (Point ((D i).baseChange L)), g • y.val = y.val := by
  classical
  choose S hs using fun i => deuring72_galois (E := E) (D := D i)
    ((v i).toAddMonoidHom.comp (QuotientAddGroup.mk' (H i))) (rat i)
  let s := Finset.univ.biUnion S
  let A := IntermediateField.adjoin K (s : Set L)
  letI : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  refine ⟨F ⊔ A, le_sup_left, IntermediateField.finiteDimensional_sup F A, ?_⟩
  intro g hg
  have comm : ∀ i (x : Point (E.baseChange L)), v i (QuotientAddGroup.mk (g • x)) =
      g • v i (QuotientAddGroup.mk x) := by
    intro i
    apply hs i g
    intro a ha
    apply hg a
    apply (show A ≤ F ⊔ A from le_sup_right)
    exact IntermediateField.subset_adjoin K (s : Set L)
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
  exact ⟨comm, fun N fixed => deuring72_three_fixed H card v N g comm fixed⟩

#print axioms deuring72_three_galois
end Q484.CrystalFull
