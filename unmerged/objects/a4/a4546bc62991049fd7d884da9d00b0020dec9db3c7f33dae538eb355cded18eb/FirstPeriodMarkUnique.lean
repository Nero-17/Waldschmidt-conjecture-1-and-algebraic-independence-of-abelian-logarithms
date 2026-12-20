import Q484.MixedSlots.FirstPeriodReductionFamily

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem firstPeriodMarkUnique {R T K : Type} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (E : R → WeierstrassCurve K) (D : R → WeierstrassCurve (ResidueField B))
    (src dst : T → R)
    {A : R → Type} [∀ i, AddCommGroup (A i)] {C : Type} [AddCommGroup C]
    (a : ∀ i, A i ≃+ (E i).toAffine.Point) (b : ∀ i, (D i).toAffine.Point ≃+ C)
    (u : ∀ l, A (src l) →+ A (dst l))
    (q : ∀ l, (D (src l)).toAffine.Point →+ (D (dst l)).toAffine.Point)
    (β : T → C →+ C)
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (hr : ∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i))
    (comm : ∀ l z, r (dst l) (a (dst l) (u l z)) = q l (r (src l) (a (src l) z)))
    (tag : ∀ l z, b (dst l) (q l z) = β l (b (src l) z)) :
    ∀ s : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (s i)) →
      ∀ l z, b (dst l) (s (dst l) (a (dst l) (u l z))) =
        β l (b (src l) (s (src l) (a (src l) z))) := by
  intro s hs
  have eq : s = r := by
    funext i
    apply AddMonoidHom.ext
    exact congrFun (TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) (hs i) (hr i))
  subst s
  intro l z
  rw [comm,tag]

#print axioms firstPeriodMarkUnique
end Q484.MixedSlots
