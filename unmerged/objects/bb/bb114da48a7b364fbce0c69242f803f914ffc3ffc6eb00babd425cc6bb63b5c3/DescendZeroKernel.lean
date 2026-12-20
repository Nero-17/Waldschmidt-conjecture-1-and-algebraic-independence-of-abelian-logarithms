import Q484.HeightFull.DescendProductAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

/-- Restrict a product chart to a section factoring through its base open.
The torus comparison is obtained by cancelling the product square. -/
theorem descendZeroKernel {S B R D T X : Scheme.{0}}
    (a : B ⟶ R) (v : D ⟶ R) (proj : X ⟶ B) (U : B.Opens)
    (chart : ((pullback.fst a v) ⁻¹ᵁ U).toScheme ⟶ X)
    (hc : IsPullback ((pullback.fst a v) ∣_ U) chart U.ι proj)
    (o : S ⟶ B) (l : S ⟶ U.toScheme) (hl : l ≫ U.ι = o)
    (t : T ⟶ S) (q : T ⟶ D) (ht : IsPullback t q (o ≫ a) v) :
    ∃ incl : T ⟶ X, IsPullback t incl o proj ∧
      ∃ k : T ⟶ ((pullback.fst a v) ⁻¹ᵁ U).toScheme,
        k ≫ chart = incl ∧ k ≫ ((pullback.fst a v) ∣_ U) = t ≫ l ∧
        k ≫ ((pullback.fst a v) ⁻¹ᵁ U).ι ≫ pullback.snd a v = q := by
  have hp := (isPullback_morphismRestrict (pullback.fst a v) U).paste_vert
    (IsPullback.of_hasPullback a v)
  have hw : (t ≫ l) ≫ U.ι ≫ a = q ≫ v := by
    rw [Category.assoc, ← Category.assoc l, hl, ht.w]
  let k := hp.lift (t ≫ l) q hw
  have hk : k ≫ ((pullback.fst a v) ∣_ U) = t ≫ l := hp.lift_fst _ _ _
  have hq : k ≫ ((pullback.fst a v) ⁻¹ᵁ U).ι ≫ pullback.snd a v = q :=
    hp.lift_snd _ _ _
  have hs : IsPullback k t ((pullback.fst a v) ∣_ U) l := by
    refine IsPullback.of_right ?_ hk hp.flip
    rw [hq, ← Category.assoc l, hl]
    exact ht.flip
  refine ⟨k ≫ chart, ?_, k, rfl, hk, hq⟩
  rw [← hl]
  exact hs.flip.paste_vert hc

#print axioms descendZeroKernel
end Q484.HeightFull
