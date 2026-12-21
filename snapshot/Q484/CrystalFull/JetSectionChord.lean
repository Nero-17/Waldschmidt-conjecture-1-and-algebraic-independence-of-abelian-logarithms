import Q484.CrystalFull.JetSectionCoords
import Q484.CrystalFull.JetSectionValue
import Q484.Crystal.ChordEncoding

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
variable {A F K : Type*} [CommRing A] [Field F] [Field K]
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι) (φ : A →+* K)

include inj in
theorem jetSection_equation (a b : A)
    (h : (W.map ι).toAffine.Equation (ι a) (ι b)) :
    (W.map φ).toAffine.Equation (φ a) (φ b) := by
  have ha : W.toAffine.Equation a b := by
    rw [equation_iff]
    apply inj
    simp only [map_add,map_mul,map_pow]
    exact (equation_iff ..).mp h
  exact ha.map φ

include inj in
theorem jetSection_chord (x y u v z t : A)
    (h : chordEquations (W.map ι).toAffine (ι x) (ι y) (ι u) (ι v) (ι z) (ι t)) :
    chordEquations (W.map φ).toAffine (φ x) (φ y) (φ u) (φ v) (φ z) (φ t) := by
  have hx : (z+W.a₂+x+u)*(x-u)^2 = (y-v)^2 + W.a₁*(y-v)*(x-u) := by
    apply inj
    simp only [map_add,map_mul,map_sub,map_pow]
    exact h.1
  have hy : (t+y+W.a₁*z+W.a₃)*(x-u) = (y-v)*(x-z) := by
    apply inj
    simp only [map_add,map_mul,map_sub]
    exact h.2
  constructor
  · have e := congrArg φ hx
    simp only [map_add,map_mul,map_sub,map_pow] at e
    exact e
  · have e := congrArg φ hy
    simp only [map_add,map_mul,map_sub] at e
    exact e

variable [IsLocalRing A] [DecidableEq F] [DecidableEq K] [DecidableEq (ResidueField A)]
    (D : WeierstrassCurve (ResidueField A))
    (r : (W.map ι).toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) (W.map ι) D r)

include inj hr in
set_option maxHeartbeats 2000000 in
theorem jetSection_transport [(W.map φ).IsElliptic] :
    ∃ q : (W.map ι).toAffine.Point → (W.map φ).toAffine.Point,
      (∀ P, r P ≠ 0 → ∀ a b : A,
        ι a = affineCoords (W.map ι).toAffine P false →
        ι b = affineCoords (W.map ι).toAffine P true →
        ∃ h : (W.map φ).toAffine.Nonsingular (φ a) (φ b), q P = Point.some _ _ h) ∧
      ∀ P Q, r P ≠ 0 → r Q ≠ 0 → r (P+Q) ≠ 0 →
        affineCoords D.toAffine (r P) false ≠ affineCoords D.toAffine (r Q) false →
        q (P+Q) = q P + q Q := by
  classical
  have coords (P : (W.map ι).toAffine.Point) : ∃ x y : A, r P ≠ 0 →
      ι x = affineCoords (W.map ι).toAffine P false ∧
      ι y = affineCoords (W.map ι).toAffine P true ∧
      residue A x = affineCoords D.toAffine (r P) false ∧
      residue A y = affineCoords D.toAffine (r P) true := by
    by_cases hp : r P = 0
    · exact ⟨0,0,fun h => (h hp).elim⟩
    obtain ⟨a,b,h⟩ := jetSection_coords ι (residue A) _ D r hr P hp
    exact ⟨a,b,fun _ => h⟩
  choose x y hxy using coords
  have aff (P : (W.map ι).toAffine.Point) (hp : r P ≠ 0) :
      P ∈ affineOpen (W.map ι).toAffine := fun h => hp (by rw [h]; exact hr.origin)
  have ns (P : (W.map ι).toAffine.Point) (hp : r P ≠ 0) :
      (W.map φ).toAffine.Nonsingular (φ (x P)) (φ (y P)) := by
    apply (W.map φ).toAffine.equation_iff_nonsingular.mp
    apply jetSection_equation W ι inj φ
    rw [(hxy P hp).1,(hxy P hp).2.1]
    cases P with
    | zero => exact (hp hr.origin).elim
    | some a b h => exact h.1
  let q (P : (W.map ι).toAffine.Point) : (W.map φ).toAffine.Point :=
    if h : r P ≠ 0 then Point.some _ _ (ns P h) else .zero
  refine ⟨q,?_,?_⟩
  · intro P hp a b ha hb
    obtain rfl := inj (ha.trans (hxy P hp).1.symm)
    obtain rfl := inj (hb.trans (hxy P hp).2.1.symm)
    exact ⟨ns P hp,dite_eq_left hp⟩
  · intro P Q hp hq hs sep
    have h := hxy P hp
    have g := hxy Q hq
    have s := hxy (P+Q) hs
    rw [← h.2.2.1,← g.2.2.1] at sep
    have ne : affineCoords (W.map ι).toAffine P false ≠
        affineCoords (W.map ι).toAffine Q false := by
      rw [← h.1,← g.1]
      exact jetSection_ne ι sep
    have add := (affine_chord_iff _ P Q (P+Q) (aff P hp) (aff Q hq) (aff _ hs) ne).mp rfl
    rw [← h.1,← h.2.1,← g.1,← g.2.1,← s.1,← s.2.1] at add
    simp only [q,dite_eq_left hp,dite_eq_left hq,dite_eq_left hs]
    exact ((chord_add_iff (ns P hp) (ns Q hq) (ns _ hs) (jetSection_ne φ sep)).mpr
      (jetSection_chord W ι inj φ _ _ _ _ _ _ add)).symm

end Q484.CrystalFull
