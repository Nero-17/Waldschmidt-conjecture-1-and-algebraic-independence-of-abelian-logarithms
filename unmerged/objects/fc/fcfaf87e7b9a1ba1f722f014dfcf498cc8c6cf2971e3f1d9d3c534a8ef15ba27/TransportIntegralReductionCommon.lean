import Q484.CrystalFull.TransportIntegralReductionPreimage
namespace Q484.Crystal
open IsLocalRing WeierstrassCurve
universe u
set_option maxHeartbeats 2000000
theorem transport_preimage_common {O F G : Type u} [CommRing O] [Field F] [Field G]
    (ρ : O →+* F) (j : F →+* G) (k : Subfield G)
    (onto : Function.Surjective (transportPreimageMap (j.comp ρ) k))
    (Y : WeierstrassCurve F) (W W₂ : WeierstrassCurve O)
    (hw : W.map ρ = Y) (hw₂ : W₂.map ρ = Y)
    (c : O) (q : F) (hc : ρ c = q)
    (mem : c ∈ transportPreimage (j.comp ρ) k)
    (A A₂ : WeierstrassCurve (transportPreimage (j.comp ρ) k))
    (ha : A.map (transportPreimage (j.comp ρ) k).subtype = transportVertical c • W)
    (ha₂ : A₂.map (transportPreimage (j.comp ρ) k).subtype = transportVertical c • W₂) :
    let S := transportPreimage (j.comp ρ) k
    letI : Algebra S k := (transportPreimageMap (j.comp ρ) k).toAlgebra
    ∃ (i : k →+* F) (t : S), j.comp i = k.subtype ∧ S.subtype t = c ∧
      (ρ.comp S.subtype) t = q ∧
      (letI : Algebra k F := i.toAlgebra
       let E := A.map (algebraMap S k)
       (algebraMap k F).comp (algebraMap S k) = ρ.comp S.subtype ∧
       A₂.map (algebraMap S k) = E ∧
       E.map (algebraMap k F) = transportVertical q • Y) := by
  intro S
  obtain ⟨i,hi⟩ := transport_preimage_embedding j k (by
    intro z hz
    obtain ⟨x,hx⟩ := onto ⟨z,hz⟩
    exact ⟨ρ x.val,congrArg k.subtype hx⟩)
  have hq : j q ∈ k := by rw [← hc]; exact mem
  obtain ⟨t,ht,htq,tower,eqV⟩ := transport_preimage_vertical ρ j k i hi Y W hw c q hc hq A ha
  obtain ⟨_,_,_,_,eqV₂⟩ := transport_preimage_vertical ρ j k i hi Y W₂ hw₂ c q hc hq A₂ ha₂
  exact ⟨i,t,hi,ht,htq,tower,transport_preimage_reflect i _ _ (eqV₂.trans eqV.symm),eqV⟩
#print axioms transport_preimage_common
end Q484.Crystal
