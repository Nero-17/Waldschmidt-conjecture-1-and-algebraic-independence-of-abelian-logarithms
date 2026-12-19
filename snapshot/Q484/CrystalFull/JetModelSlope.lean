import Q484.CrystalFull.JetSectionValue
import Q484.CrystalFull.JetLabelLift

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing
variable {A Ω K k : Type} [CommRing A] [IsLocalRing A]
  [Field Ω] [CharZero Ω] [Field K] [CharZero K] [Field k]
  [DecidableEq Ω] [DecidableEq K] [DecidableEq k]

def JetModelSlopeLaw (D : WeierstrassCurve k) (E : WeierstrassCurve Ω) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → Ω) : Prop :=
  ∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
    affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
    TraceSlopeRep E.toAffine (affineCoords E.toAffine (jetLabelPoint e T) false)
      (affineCoords E.toAffine (jetLabelPoint e T) true)
      (affineCoords E.toAffine (jetLabelPoint e U) false)
      (affineCoords E.toAffine (jetLabelPoint e U) true)
      (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2)

variable [DecidableEq (ResidueField A)] (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
  (N : ℕ) (unit : IsUnit (N : A)) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
  (ι : A →+* Ω) (inj : Function.Injective ι)
  (E : WeierstrassCurve Ω) (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
  (b : D.toAffine.Point → Ω) (src : JetModelSlopeLaw D E e b)
  (x y : D.toAffine.Point → A)

include unit card inj src in
theorem jetModelSlope_section (ev : A →+* K) (V : WeierstrassCurve K)
    (v : killedBy N V.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (B : D.toAffine.Point → K) (dst : JetModelSlopeLaw D V v B)
    (coords : ∀ T, N • T = 0 → T ≠ 0 →
      ι (x T) = affineCoords E.toAffine (jetLabelPoint e T) false ∧
      ι (y T) = affineCoords E.toAffine (jetLabelPoint e T) true ∧
      residue A (x T) = affineCoords D.toAffine T false ∧
      ev (x T) = affineCoords V.toAffine (jetLabelPoint v T) false ∧
      ev (y T) = affineCoords V.toAffine (jetLabelPoint v T) true) :
    ∃ d : D.toAffine.Point → A, ∀ T, N • T = 0 → T ≠ 0 →
      ι (d T) = b T-E.a₁/2 ∧ ev (d T) = B T-V.a₁/2 := by
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map ι).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  refine jetSection_value D.toAffine N hn unit card x y (fun T ht nt => (coords T ht nt).2.2.1)
    ι inj ev E.toAffine V.toAffine b B ?_ ?_
  · intro T U ht hu nt nu sep
    obtain ⟨hx,hy,hr,_⟩ := coords T ht nt
    obtain ⟨gx,gy,gr,_⟩ := coords U hu nu
    rw [hr,gr] at sep
    rw [hx,hy,gx,gy]
    exact src T U ht hu nt nu sep
  · intro T U ht hu nt nu sep
    obtain ⟨_,_,hr,hx,hy⟩ := coords T ht nt
    obtain ⟨_,_,gr,gx,gy⟩ := coords U hu nu
    rw [hr,gr] at sep
    rw [hx,hy,gx,gy]
    exact dst T U ht hu nt nu sep

include unit card inj src in
theorem jetModelSlope_both
    (ev₀ ev : A →+* K) (V₀ V : WeierstrassCurve K)
    (v₀ : killedBy N V₀.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (v : killedBy N V.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (B₀ B : D.toAffine.Point → K)
    (center : JetModelSlopeLaw D V₀ v₀ B₀) (dst : JetModelSlopeLaw D V v B)
    (coords : ∀ T, N • T = 0 → T ≠ 0 →
      ι (x T) = affineCoords E.toAffine (jetLabelPoint e T) false ∧
      ι (y T) = affineCoords E.toAffine (jetLabelPoint e T) true ∧
      residue A (x T) = affineCoords D.toAffine T false ∧
      residue A (y T) = affineCoords D.toAffine T true ∧
      ev₀ (x T) = affineCoords V₀.toAffine (jetLabelPoint v₀ T) false ∧
      ev₀ (y T) = affineCoords V₀.toAffine (jetLabelPoint v₀ T) true ∧
      ev (x T) = affineCoords V.toAffine (jetLabelPoint v T) false ∧
      ev (y T) = affineCoords V.toAffine (jetLabelPoint v T) true) :
    ∃ d : D.toAffine.Point → A, ∀ T, N • T = 0 → T ≠ 0 →
      ι (d T) = b T-E.a₁/2 ∧ ev₀ (d T) = B₀ T-V₀.a₁/2 ∧ ev (d T) = B T-V.a₁/2 := by
  obtain ⟨d₀,h₀⟩ := jetModelSlope_section D N unit card ι inj E e b src x y ev₀ V₀ v₀ B₀ center (by
    intro T ht nt
    obtain ⟨hx,hy,hr,_,gx,gy,_⟩ := coords T ht nt
    exact ⟨hx,hy,hr,gx,gy⟩)
  obtain ⟨d,h⟩ := jetModelSlope_section D N unit card ι inj E e b src x y ev V v B dst (by
    intro T ht nt
    obtain ⟨hx,hy,hr,_,_,_,gx,gy⟩ := coords T ht nt
    exact ⟨hx,hy,hr,gx,gy⟩)
  refine ⟨d,?_⟩
  intro T ht nt
  have same : d T = d₀ T := inj ((h T ht nt).1.trans (h₀ T ht nt).1.symm)
  exact ⟨(h T ht nt).1,(congrArg ev₀ same).trans (h₀ T ht nt).2,(h T ht nt).2⟩

end Q484.CrystalFull
