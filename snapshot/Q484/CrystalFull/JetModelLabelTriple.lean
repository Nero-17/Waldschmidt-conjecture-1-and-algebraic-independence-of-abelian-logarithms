import Q484.CrystalFull.JetModelLabelCoords

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine

set_option maxHeartbeats 2500000 in
theorem jetModelLabelTriple
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    [HenselianRing A (maximalIdeal A)]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (ψ φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm₁ : ∀ a, π (ψ a) = residue A a) (comm : ∀ a, π (φ a) = residue A a) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (E : WeierstrassCurve F) (U V : WeierstrassCurve K) [U.IsElliptic] [E.IsElliptic] [V.IsElliptic]
    (source : E = W.map ι) (center : U = W.map (i.comp ψ)) (target : V = W.map (i.comp φ)) (special : D = W.map (residue A))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r₁ : U.toAffine.Point → D.toAffine.Point) (hr₁ : TracePointResidue i π U D r₁)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {N : ℕ} (unit : IsUnit (N : A))
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (add₀ : JetLabelAdd N r₀) (add₁ : JetLabelAdd N r₁) (add : JetLabelAdd N r)
    (small : (3 ∣ N ∧ IsUnit (3:A) ∧
      Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} = 3^2) ∨
      (4 ∣ N ∧ IsUnit (4:A) ∧ Nat.card {P : D.toAffine.Point // (4:ℕ) • P = 0} = 4^2 ∧
        Nat.card {P : D.toAffine.Point // (2:ℕ) • P = 0} = 2^2))
    {n : ℕ} (dvd : n ∣ N) :
    ∃ (e₀ : killedBy n E.toAffine.Point ≃+ killedBy n D.toAffine.Point)
      (e₁ : killedBy n U.toAffine.Point ≃+ killedBy n D.toAffine.Point)
      (e : killedBy n V.toAffine.Point ≃+ killedBy n D.toAffine.Point),
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e₁ P).val = r₁ P.val) ∧
      (∀ P, (e P).val = r P.val) ∧
      ∃ x y : D.toAffine.Point → A, ∀ T, n • T = 0 → T ≠ 0 →
        ι (x T) = affineCoords E.toAffine (jetLabelPoint e₀ T) false ∧
        ι (y T) = affineCoords E.toAffine (jetLabelPoint e₀ T) true ∧
        residue A (x T) = affineCoords D.toAffine T false ∧
        residue A (y T) = affineCoords D.toAffine T true ∧
        i (ψ (x T)) = affineCoords U.toAffine (jetLabelPoint e₁ T) false ∧
        i (ψ (y T)) = affineCoords U.toAffine (jetLabelPoint e₁ T) true ∧
        i (φ (x T)) = affineCoords V.toAffine (jetLabelPoint e T) false ∧
        i (φ (y T)) = affineCoords V.toAffine (jetLabelPoint e T) true := by
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map ι).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  obtain ⟨e₀,e₁,h₀,h₁⟩ := jetLabelHenselBoth D W ι inj ψ i π comm₁ localUnit E U source center
    special r₀ hr₀ r₁ hr₁ unit cardE cardD add₀ add₁ small (dvd_refl N)
  obtain ⟨_,e,_,he⟩ := jetLabelHenselBoth D W ι inj φ i π comm localUnit E V source target
    special r₀ hr₀ r hr unit cardE cardD add₀ add small (dvd_refl N)
  obtain ⟨x,y,h⟩ := jetModelLabelCoords D W ι inj ψ i π comm₁ E U source center
    r₀ hr₀ r₁ hr₁ dvd hn cardD add₀ e₀ e₁ h₀ h₁
  obtain ⟨x',y',h'⟩ := jetModelLabelCoords D W ι inj φ i π comm E V source target
    r₀ hr₀ r hr dvd hn cardD add₀ e₀ e h₀ he
  refine ⟨jetLabelDown e₀ dvd,jetLabelDown e₁ dvd,jetLabelDown e dvd,
    jetLabelDown_spec e₀ dvd h₀,jetLabelDown_spec e₁ dvd h₁,jetLabelDown_spec e dvd he,x,y,?_⟩
  intro T ht nt
  obtain ⟨sx,sy,rx,ry,cx,cy⟩ := h T ht nt
  obtain ⟨sx',sy',_,_,tx,ty⟩ := h' T ht nt
  rw [inj (sx'.trans sx.symm)] at tx
  rw [inj (sy'.trans sy.symm)] at ty
  exact ⟨sx,sy,rx,ry,cx,cy,tx,ty⟩

end Q484.CrystalFull
