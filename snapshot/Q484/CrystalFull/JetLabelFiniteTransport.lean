import Q484.CrystalFull.JetLabelFinite
import Q484.CrystalFull.JetSectionGeometric
import Q484.CrystalFull.JetSectionSpecialize

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine

set_option maxHeartbeats 2400000 in
theorem jetLabelFiniteTransport {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (N : ℕ) (hn : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (add : JetLabelAdd N r₀)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 → ∃ P, N • P = 0 ∧ r₀ P = T)
    (a b : A) (P : E.toAffine.Point) (ht : N • P = 0) (nt : r₀ P ≠ 0)
    (hx : ι a = affineCoords E.toAffine P false) (hy : ι b = affineCoords E.toAffine P true) :
    ∃ h : V.toAffine.Nonsingular (i (φ a)) (i (φ b)),
      N • (Point.some (i (φ a)) (i (φ b)) h : V.toAffine.Point) = 0 := by
  subst E V
  obtain ⟨q,coords,plus⟩ := jetSection_transport W ι inj (i.comp φ) D r₀ hr₀
  obtain ⟨h,he⟩ := coords P nt a b hx hy
  have ind := jetSection_cycle D (add.hom (dvd_refl N)) N hn card (by
    intro T hT
    obtain ⟨Q,hQ,e⟩ := lift T hT
    exact ⟨⟨Q,hQ⟩,e⟩) (fun X => q X.val)
    (fun X Y => plus X.val Y.val) ⟨P,ht⟩ (Subtype.ext ht) nt
  refine ⟨h,?_⟩
  change N • q P = 0 at ind
  rw [he] at ind
  exact ind

end Q484.CrystalFull
