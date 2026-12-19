import Q484.CrystalFull.JetLabelHenselBoth

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

set_option maxHeartbeats 2500000 in
theorem jetModelLabelCoords
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a)
    (E : WeierstrassCurve F) [E.IsElliptic] (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {L N : ℕ} (dvd : N ∣ L) (hl : 0 < L)
    (card : Nat.card {P : D.toAffine.Point // L • P = 0} = L^2)
    (add₀ : JetLabelAdd L r₀)
    (e₀ : killedBy L E.toAffine.Point ≃+ killedBy L D.toAffine.Point)
    (e : killedBy L V.toAffine.Point ≃+ killedBy L D.toAffine.Point)
    (he₀ : ∀ P, (e₀ P).val = r₀ P.val) (he : ∀ P, (e P).val = r P.val) :
    ∃ x y : D.toAffine.Point → A, ∀ T, N • T = 0 → T ≠ 0 →
      ι (x T) = affineCoords E.toAffine (jetLabelPoint (jetLabelDown e₀ dvd) T) false ∧
      ι (y T) = affineCoords E.toAffine (jetLabelPoint (jetLabelDown e₀ dvd) T) true ∧
      residue A (x T) = affineCoords D.toAffine T false ∧
      residue A (y T) = affineCoords D.toAffine T true ∧
      i (φ (x T)) = affineCoords V.toAffine (jetLabelPoint (jetLabelDown e dvd) T) false ∧
      i (φ (y T)) = affineCoords V.toAffine (jetLabelPoint (jetLabelDown e dvd) T) true := by
  have lift (T : D.toAffine.Point) (ht : L • T = 0) :
      ∃ P, L • P = 0 ∧ r₀ P = T := ⟨_,jetLabelPoint_of_spec e₀ he₀ T ht⟩
  obtain ⟨s,x,y,h⟩ := jetSection_lifts ι (residue A) E D r₀ hr₀ L lift
  refine ⟨x,y,?_⟩
  intro T ht nt
  obtain ⟨hp,red,hx,hy,rx,ry⟩ := h T (jetLabelMultiple dvd ht) nt
  obtain ⟨hd,hd'⟩ := jetLabelFiniteTransport D W ι inj φ i π E V source target r₀ hr₀
    L hl card add₀ lift _ _ _ hp (by rw [red]; exact nt) hx hy
  obtain ⟨hs,rs⟩ := jetLabelPoint_of_spec _ (jetLabelDown_spec e₀ dvd he₀) T ht
  obtain ⟨hv,rv⟩ := jetLabelPoint_of_spec _ (jetLabelDown_spec e dvd he) T ht
  have eq := jetLabelInj_of_spec e₀ he₀ _ _ hp (jetLabelMultiple dvd hs) (red.trans rs.symm)
  rw [eq] at hx hy
  exact ⟨hx,hy,rx,ry,jetSection_match i π V D r hr L (jetLabelInj_of_spec e he)
    T nt _ (jetLabelMultiple dvd hv) rv _ _ hd hd' ((comm _).trans rx) ((comm _).trans ry)⟩

end Q484.CrystalFull
