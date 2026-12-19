import Q484.CrystalFull.JetLabelTransport

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

set_option maxHeartbeats 2200000 in
theorem jetLabelBoth
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ)) (special : D = W.map (residue A))
    (r₀ : E.toAffine.Point →+ D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point →+ D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {N : ℕ} (unit : IsUnit (N : A))
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (aux : JetLabelAux E D r₀) :
    ∃ (e₀ : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
      (e : killedBy N V.toAffine.Point ≃+ killedBy N D.toAffine.Point),
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e P).val = r P.val) := by
  obtain ⟨e₀,he₀⟩ := jetLabelEquivOfAux E D r₀ W ι (residue A)
    (fun z => (residue_ne_zero_iff_isUnit z).mp) source special hr₀ unit aux cardE cardD
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map ι).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  have lift := jetSection_surjective r₀ e₀ he₀
  have transfer := jetLabelTransport D W ι inj φ i π comm E V source target r₀ hr₀ r hr N
    hn cardD (by
      intro T ht
      obtain ⟨P,_,hP⟩ := lift T ht
      exact ⟨P,hP⟩)
  have aux' : JetLabelAux V D r := by
    obtain ⟨P,hp,g⟩ := aux
    obtain ⟨Q,hq,_⟩ := transfer P hp
    exact ⟨Q,by rw [hq]; exact hp,by rw [hq]; exact g⟩
  have v : V = (W.map φ).map i := by rw [target,WeierstrassCurve.map_map]
  have d : D = (W.map φ).map π := by
    rw [special,WeierstrassCurve.map_map,show π.comp φ = residue A from RingHom.ext comm]
  have hn' : IsUnit (N : R) := by simpa only [map_natCast] using unit.map φ
  have hinj := jetLabelInjOfAux V D r (W.map φ) i π localUnit v d hr hn' aux'
  have surj : Function.Surjective (torsionProjection N r) := by
    intro T
    by_cases ht : T.val = 0
    · exact ⟨0,by rw [map_zero]; exact Subtype.ext ht.symm⟩
    obtain ⟨P,hP,hpt⟩ := lift T.val T.property
    obtain ⟨Q,hq,hQt⟩ := transfer P (hpt ▸ ht : r₀ P ≠ 0)
    exact ⟨⟨Q,hQt hP⟩,Subtype.ext (hq.trans hpt)⟩
  exact ⟨e₀,AddEquiv.ofBijective (torsionProjection N r) ⟨hinj,surj⟩,he₀,fun _ => rfl⟩

end Q484.CrystalFull
