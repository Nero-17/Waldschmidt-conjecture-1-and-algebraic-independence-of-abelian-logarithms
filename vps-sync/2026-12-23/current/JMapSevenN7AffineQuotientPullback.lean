import JMapSevenN7AffineQuotientFactor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Projection.N7AffineQuotient
universe u
set_option backward.isDefEq.respectTransparency false

/-- The kernel test on all schemes identifies the quotient with the
scheme-theoretic fibre, retaining the entire ideal, including nilpotents. -/
theorem pullbackOfKernel (X : Scheme.{u}) [IsAffine X] (J : Ideal Γ(X, ⊤))
    {Y T : Scheme.{u}} (f : X ⟶ Y) (s : T ⟶ Y) [Mono s]
    (criterion : ∀ (S : Scheme.{u}) (u : S ⟶ X),
      J ≤ RingHom.ker u.appTop.hom ↔ ∃ v : S ⟶ T, u ≫ f = v ≫ s) :
    ∃ t : Spec (.of (Γ(X, ⊤) ⧸ J)) ⟶ T, IsPullback (immersion X J) t f s := by
  obtain ⟨t, ht⟩ := (criterion _ (immersion X J)).mp (definingIdeal X J).ge
  have lifts (c : PullbackCone f s) :
      ∃ g : c.pt ⟶ Spec (.of (Γ(X, ⊤) ⧸ J)), g ≫ immersion X J = c.fst :=
    ((uniqueFactor X J c.pt c.fst).mpr
      ((criterion c.pt c.fst).mpr ⟨c.snd, c.condition⟩)).exists
  choose lift fac using lifts
  refine ⟨t, ⟨ht⟩, ⟨PullbackCone.IsLimit.mk ht lift fac ?_ ?_⟩⟩
  · intro c
    apply (cancel_mono s).mp
    rw [Category.assoc, ← ht, ← Category.assoc, fac, c.condition]
  · intro c m hm _
    exact (cancel_mono (immersion X J)).mp (hm.trans (fac c).symm)

#print axioms pullbackOfKernel
end Q484.Projection.N7AffineQuotient
