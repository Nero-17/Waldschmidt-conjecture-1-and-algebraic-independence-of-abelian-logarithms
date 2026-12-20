import Q484.CrystalFull.JetSectionGeometric
import Q484.CrystalFull.JetSectionSpecialize

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

set_option maxHeartbeats 3600000 in
theorem jetSection_model
    {A R F K : Type*} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [CharZero F] [Field K] [CharZero K]
    [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (E : WeierstrassCurve F) [E.IsElliptic] (V : WeierstrassCurve K) [V.IsElliptic]
    (N : ℕ) (hn : 0 < N) (unit : IsUnit (N : A))
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (ι : A →+* F) (inj : Function.Injective ι)
    (r₀ : E.toAffine.Point →+ D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 →
      ∃ P : E.toAffine.Point, N • P = 0 ∧ r₀ P = T)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    (uniq : ∀ P Q : V.toAffine.Point, N • P = 0 → N • Q = 0 → r P = r Q → P = Q)
    (s : D.toAffine.Point → V.toAffine.Point)
    (label : ∀ T, N • T = 0 → T ≠ 0 → N • s T = 0 ∧ r (s T) = T)
    (W : WeierstrassCurve A) (source : E = W.map ι) (target : V = W.map (i.comp φ))
    (b : D.toAffine.Point → F) (B : D.toAffine.Point → K)
    (src : ∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
      ∀ P Q, N • P = 0 → N • Q = 0 → r₀ P = T → r₀ Q = U →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2))
    (dst : ∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
      TraceSlopeRep V.toAffine (affineCoords V.toAffine (s T) false)
        (affineCoords V.toAffine (s T) true) (affineCoords V.toAffine (s U) false)
        (affineCoords V.toAffine (s U) true) (B T-V.a₁/2) (B U-V.a₁/2) (B (T+U)-V.a₁/2)) :
    ∃ (p : D.toAffine.Point → E.toAffine.Point) (x y d : D.toAffine.Point → A),
      ∀ T, N • T = 0 → T ≠ 0 →
        N • p T = 0 ∧ r₀ (p T) = T ∧
        ι (x T) = affineCoords E.toAffine (p T) false ∧
        ι (y T) = affineCoords E.toAffine (p T) true ∧
        ι (d T) = b T-E.a₁/2 ∧
        i (φ (x T)) = affineCoords V.toAffine (s T) false ∧
        i (φ (y T)) = affineCoords V.toAffine (s T) true ∧
        i (φ (d T)) = B T-V.a₁/2 := by
  subst E
  subst V
  refine jetSection_geometric D _ _ N hn unit card ι inj r₀ hr₀ lift φ i π comm r hr uniq s
    label ?_ b B src dst
  apply jetSection_specialize W ι inj (i.comp φ) D r₀ hr₀ N hn card
  intro T ht
  obtain ⟨P,_,hp⟩ := lift T ht
  exact ⟨P,hp⟩

end Q484.CrystalFull
