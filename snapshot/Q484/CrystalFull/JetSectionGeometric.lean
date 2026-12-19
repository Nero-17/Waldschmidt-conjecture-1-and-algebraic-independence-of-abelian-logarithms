import Q484.CrystalFull.JetSectionValue
import Q484.CrystalFull.JetSectionCoords

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

set_option maxHeartbeats 3600000 in
theorem jetSection_geometric
    {A R F K : Type*} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [CharZero F] [Field K] [CharZero K]
    [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (E : WeierstrassCurve F) [E.IsElliptic] (V : WeierstrassCurve K) [V.IsElliptic]
    (N : ℕ) (hn : 0 < N) (unit : IsUnit (N : A))
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (ι : A →+* F) (inj : Function.Injective ι)
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 →
      ∃ P : E.toAffine.Point, N • P = 0 ∧ r₀ P = T)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    (uniq : ∀ P Q : V.toAffine.Point, N • P = 0 → N • Q = 0 → r P = r Q → P = Q)
    (s : D.toAffine.Point → V.toAffine.Point)
    (label : ∀ T, N • T = 0 → T ≠ 0 → N • s T = 0 ∧ r (s T) = T)
    (specialize : ∀ (a b : A) (P : E.toAffine.Point), N • P = 0 → r₀ P ≠ 0 →
      ι a = affineCoords E.toAffine P false → ι b = affineCoords E.toAffine P true →
      ∃ h : V.toAffine.Nonsingular (i (φ a)) (i (φ b)),
        N • (Point.some (i (φ a)) (i (φ b)) h : V.toAffine.Point) = 0)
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
  obtain ⟨p,x,y,hp⟩ := jetSection_lifts ι (residue A) E D r₀ hr₀ N lift
  have eval (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
      i (φ (x T)) = affineCoords V.toAffine (s T) false ∧
      i (φ (y T)) = affineCoords V.toAffine (s T) true := by
    obtain ⟨htp,rp,hx,hy,rx,ry⟩ := hp T ht nt
    obtain ⟨h,hh⟩ := specialize _ _ _ htp (by rw [rp]; exact nt) hx hy
    exact jetSection_match i π V D r hr N uniq T nt (s T) (label T ht nt).1
      (label T ht nt).2 _ _ h hh ((comm _).trans rx) ((comm _).trans ry)
  have red (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :=
    (hp T ht nt).2.2.2.2.1
  obtain ⟨d,hd⟩ := jetSection_value D.toAffine N hn unit card x y red ι inj (i.comp φ)
    E.toAffine V.toAffine b B (by
      intro T U ht hu nt nu sep
      obtain ⟨htp,rp,hx,hy,rx,_⟩ := hp T ht nt
      obtain ⟨huq,rq,ux,uy,ru,_⟩ := hp U hu nu
      rw [rx,ru] at sep
      rw [hx,hy,ux,uy]
      exact src T U ht hu nt nu sep _ _ htp huq rp rq) (by
      intro T U ht hu nt nu sep
      rw [red T ht nt,red U hu nu] at sep
      simp only [RingHom.comp_apply,(eval T ht nt).1,(eval T ht nt).2,
        (eval U hu nu).1,(eval U hu nu).2]
      exact dst T U ht hu nt nu sep)
  refine ⟨p,x,y,d,fun T ht nt => ?_⟩
  obtain ⟨htp,rp,hx,hy,_⟩ := hp T ht nt
  exact ⟨htp,rp,hx,hy,(hd T ht nt).1,(eval T ht nt).1,(eval T ht nt).2,(hd T ht nt).2⟩

end Q484.CrystalFull
