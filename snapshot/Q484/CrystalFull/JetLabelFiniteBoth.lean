import Q484.CrystalFull.JetLabelFiniteTransport

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine

set_option maxHeartbeats 2500000 in
theorem jetLabelFiniteBoth
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [V.IsElliptic]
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
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e P).val = r P.val) := by
  obtain ⟨e₀,he₀⟩ := jetLabelFiniteEquiv E D r₀ N W ι (residue A)
    (fun z => (residue_ne_zero_iff_isUnit z).mp) source special hr₀ unit aux add₀ cardE cardD
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map ι).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  have lift (T : D.toAffine.Point) (ht : N • T = 0) :
      ∃ P, N • P = 0 ∧ r₀ P = T :=
    ⟨_,jetLabelPoint_of_spec e₀ he₀ T ht⟩
  have transfer (P : E.toAffine.Point) (ht : N • P = 0) (hp : r₀ P ≠ 0) :
      ∃ Q, N • Q = 0 ∧ r Q = r₀ P := by
    obtain ⟨a,b,ha,hb,rx,ry⟩ := jetSection_coords ι (residue A) E D r₀ hr₀ P hp
    obtain ⟨h,ht'⟩ := jetLabelFiniteTransport D W ι inj φ i π E V source target r₀ hr₀ N hn
      cardD add₀ lift a b P ht hp ha hb
    obtain ⟨hd,he⟩ := hr.integral (φ a) (φ b) h
    refine ⟨_,ht',he.trans ?_⟩
    generalize r₀ P = T at hp rx ry ⊢
    cases T with
    | zero => exact (hp rfl).elim
    | some x y hxy =>
      rw [Point.some.injEq]
      exact ⟨(comm a).trans rx,(comm b).trans ry⟩
  have aux' : JetLabelFiniteAux V D r N := by
    obtain ⟨P,hP,hp,g⟩ := aux
    obtain ⟨Q,hQ,hq⟩ := transfer P hP hp
    exact ⟨Q,hQ,by rw [hq]; exact hp,by rw [hq]; exact g⟩
  have v : V = (W.map φ).map i := by rw [target,WeierstrassCurve.map_map]
  have d : D = (W.map φ).map π := by
    rw [special,WeierstrassCurve.map_map,show π.comp φ = residue A from RingHom.ext comm]
  have hn' : IsUnit (N : R) := by simpa only [map_natCast] using unit.map φ
  have hinj := jetLabelFiniteInj V D r N (W.map φ) i π localUnit v d hr hn' aux' add
  have surj : Function.Surjective (add.torsion (dvd_refl N)) := by
    intro T
    by_cases ht : T.val = 0
    · exact ⟨0,by rw [map_zero]; exact Subtype.ext ht.symm⟩
    obtain ⟨P,hP,hpt⟩ := lift T.val T.property
    obtain ⟨Q,hQ,hq⟩ := transfer P hP (by rw [hpt]; exact ht)
    exact ⟨⟨Q,hQ⟩,Subtype.ext (hq.trans hpt)⟩
  exact ⟨e₀,AddEquiv.ofBijective (add.torsion (dvd_refl N)) ⟨hinj,surj⟩,he₀,fun _ => rfl⟩

end Q484.CrystalFull
