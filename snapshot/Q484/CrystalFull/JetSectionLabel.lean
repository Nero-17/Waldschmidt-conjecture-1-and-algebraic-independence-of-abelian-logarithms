import Q484.CrystalFull.JetSectionCoords
import Q484.CrystalFull.JetLabelReduction

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve WeierstrassCurve.Affine

variable {A R F k : Type} [CommRing A] [CommRing R] [Field F] [Field k]
    [DecidableEq F] [DecidableEq k] {E : WeierstrassCurve F} {D : WeierstrassCurve k}
    (i : R →+* F) (π : R →+* k) (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue i π E D r) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (he : ∀ P, (e P).val = r P.val)

include he in
theorem jetSection_injective (P Q : E.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
    (h : r P = r Q) : P = Q := by
  have eq : e ⟨P,hp⟩ = e ⟨Q,hq⟩ := Subtype.ext
    ((he ⟨P,hp⟩).trans (h.trans (he ⟨Q,hq⟩).symm))
  exact congrArg Subtype.val (e.injective eq)

include he in
theorem jetSection_surjective (T : D.toAffine.Point) (ht : N • T = 0) :
    ∃ P : E.toAffine.Point, N • P = 0 ∧ r P = T := by
  exact ⟨(e.symm ⟨T,ht⟩).val,(e.symm ⟨T,ht⟩).property,
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨T,ht⟩))⟩

include hr he in
theorem jetSection_label [E.IsElliptic] [D.IsElliptic]
    (φ : A →+* R) (ρ : A →+* k) (comm : ∀ a, π (φ a) = ρ a)
    (T : killedBy N D.toAffine.Point) (nt : T.val ≠ 0)
    (a b : A) (hx : ρ a = affineCoords D.toAffine T.val false)
    (hy : ρ b = affineCoords D.toAffine T.val true)
    (h : E.toAffine.Nonsingular (i (φ a)) (i (φ b)))
    (ht : N • (Point.some (i (φ a)) (i (φ b)) h : E.toAffine.Point) = 0) :
    i (φ a) = affineCoords E.toAffine (e.symm T).val false ∧
    i (φ b) = affineCoords E.toAffine (e.symm T).val true := by
  exact jetSection_match i π E D r hr N (jetSection_injective r e he)
    T.val nt (e.symm T).val (e.symm T).property
    ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply T)))
    _ _ h ht ((comm a).trans hx) ((comm b).trans hy)

end Q484.CrystalFull
