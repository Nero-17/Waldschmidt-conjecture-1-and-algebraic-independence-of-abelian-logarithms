import Q484.CrystalFull.JetLabelFiniteBoth
import Q484.CrystalFull.JetLabelLift

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

set_option maxHeartbeats 3600000 in
theorem jetLabelFiniteModel
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [CharZero F] [Field K] [CharZero K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (E : WeierstrassCurve F) [E.IsElliptic] (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ)) (special : D = W.map (residue A))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {N : ℕ} (unit : IsUnit (N : A))
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (add₀ : JetLabelAdd N r₀) (add : JetLabelAdd N r)
    (aux : JetLabelFiniteAux E D r₀ N) :
    ∃ (e₀ : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
      (e : killedBy N V.toAffine.Point ≃+ killedBy N D.toAffine.Point),
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e P).val = r P.val) ∧
      ∀ (b : D.toAffine.Point → F) (B : D.toAffine.Point → K),
      (∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
        affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
        TraceSlopeRep E.toAffine (affineCoords E.toAffine (jetLabelPoint e₀ T) false)
          (affineCoords E.toAffine (jetLabelPoint e₀ T) true)
          (affineCoords E.toAffine (jetLabelPoint e₀ U) false)
          (affineCoords E.toAffine (jetLabelPoint e₀ U) true)
          (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2)) →
      (∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
        affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
        TraceSlopeRep V.toAffine (affineCoords V.toAffine (jetLabelPoint e T) false)
          (affineCoords V.toAffine (jetLabelPoint e T) true)
          (affineCoords V.toAffine (jetLabelPoint e U) false)
          (affineCoords V.toAffine (jetLabelPoint e U) true)
          (B T-V.a₁/2) (B U-V.a₁/2) (B (T+U)-V.a₁/2)) →
      ∃ x y d : D.toAffine.Point → A, ∀ T, N • T = 0 → T ≠ 0 →
        ι (x T) = affineCoords E.toAffine (jetLabelPoint e₀ T) false ∧
        ι (y T) = affineCoords E.toAffine (jetLabelPoint e₀ T) true ∧
        ι (d T) = b T-E.a₁/2 ∧
        i (φ (x T)) = affineCoords V.toAffine (jetLabelPoint e T) false ∧
        i (φ (y T)) = affineCoords V.toAffine (jetLabelPoint e T) true ∧
        i (φ (d T)) = B T-V.a₁/2 := by
  obtain ⟨e₀,e,he₀,he⟩ := jetLabelFiniteBoth D W ι inj φ i π comm localUnit E V source target
    special r₀ hr₀ r hr unit cardE cardD add₀ add aux
  refine ⟨e₀,e,he₀,he,?_⟩
  intro b B src dst
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map ι).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  have unique (T : D.toAffine.Point) (ht : N • T = 0)
      (P : E.toAffine.Point) (hp : N • P = 0) (h : r₀ P = T) : P = jetLabelPoint e₀ T := by
    obtain ⟨h₁,h₂⟩ := jetLabelPoint_of_spec e₀ he₀ T ht
    exact jetLabelInj_of_spec e₀ he₀ _ _ hp h₁ (h.trans h₂.symm)
  have lift (T : D.toAffine.Point) (ht : N • T = 0) :
      ∃ P, N • P = 0 ∧ r₀ P = T := ⟨_,jetLabelPoint_of_spec e₀ he₀ T ht⟩
  obtain ⟨p,x,y,d,hp⟩ := jetSection_geometric D E V N hn unit cardD ι inj r₀ hr₀
    lift φ i π comm r hr (jetLabelInj_of_spec e he)
    (jetLabelPoint e) (fun T ht _ => jetLabelPoint_of_spec e he T ht)
    (jetLabelFiniteTransport D W ι inj φ i π E V source target r₀ hr₀ N hn cardD add₀ lift)
    b B (by
      intro T U ht hu nt nu sep P Q hP hQ h₁ h₂
      rw [unique T ht P hP h₁,unique U hu Q hQ h₂]
      exact src T U ht hu nt nu sep) dst
  refine ⟨x,y,d,?_⟩
  intro T ht nt
  obtain ⟨h₁,h₂,h⟩ := hp T ht nt
  rw [unique T ht _ h₁ h₂] at h
  exact h

end Q484.CrystalFull

