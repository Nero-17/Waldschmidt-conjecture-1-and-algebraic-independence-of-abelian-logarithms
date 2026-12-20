import Q484.CrystalFull.TransportPreimageChanged
import Q484.CrystalFull.TransportAvoidKernelBase
namespace Q484.Crystal
open IsLocalRing WeierstrassCurve
universe u
set_option maxHeartbeats 2400000

theorem transport_preimage_embedding {F G : Type u} [Field F] [Field G]
    (j : F →+* G) (k : Subfield G) (inc : ∀ z ∈ k, ∃ x, j x = z) :
    ∃ i : k →+* F, j.comp i = k.subtype := by
  classical
  choose a ha using fun z : k => inc z z.property
  let i : k →+* F :=
    { toFun := a
      map_zero' := j.injective (by rw [ha,map_zero]; rfl)
      map_one' := j.injective (by rw [ha,map_one]; rfl)
      map_add' := fun x y => j.injective (by rw [ha,map_add,ha,ha]; rfl)
      map_mul' := fun x y => j.injective (by rw [ha,map_mul,ha,ha]; rfl) }
  exact ⟨i,RingHom.ext ha⟩

theorem transport_preimage_vertical {O F G : Type u} [CommRing O] [Field F] [Field G]
    (ρ : O →+* F) (j : F →+* G) (k : Subfield G) (i : k →+* F) (hi : j.comp i = k.subtype)
    (Y : WeierstrassCurve F) (W : WeierstrassCurve O) (hw : W.map ρ = Y)
    (c : O) (q : F) (hc : ρ c = q) (hq : j q ∈ k)
    (A : WeierstrassCurve (transportPreimage (j.comp ρ) k))
    (ha : A.map (transportPreimage (j.comp ρ) k).subtype = transportVertical c • W) :
    let S := transportPreimage (j.comp ρ) k
    letI : Algebra S k := (transportPreimageMap (j.comp ρ) k).toAlgebra
    letI : Algebra k F := i.toAlgebra
    ∃ t : S, S.subtype t = c ∧ (ρ.comp S.subtype) t = q ∧
      (algebraMap k F).comp (algebraMap S k) = ρ.comp S.subtype ∧
      (A.map (algebraMap S k)).map (algebraMap k F) = transportVertical q • Y := by
  intro S
  have ht : c ∈ S := show j (ρ c) ∈ k from hc.symm ▸ hq
  have tower : i.comp (transportPreimageMap (j.comp ρ) k) = ρ.comp S.subtype := by
    apply RingHom.ext
    intro x
    apply j.injective
    exact DFunLike.congr_fun hi (transportPreimageMap (j.comp ρ) k x)
  refine ⟨⟨c,ht⟩,rfl,hc,tower,?_⟩
  change (A.map (transportPreimageMap (j.comp ρ) k)).map i = _
  rw [WeierstrassCurve.map_map,tower,← WeierstrassCurve.map_map,ha,transport_vertical_curve,hc,hw]

theorem transport_preimage_reflect {k G : Type u} [Field k] [Field G]
    (j : k →+* G) (E D : WeierstrassCurve k) (h : E.map j = D.map j) : E = D := by
  ext1
  · exact j.injective (congrArg WeierstrassCurve.a₁ h)
  · exact j.injective (congrArg WeierstrassCurve.a₂ h)
  · exact j.injective (congrArg WeierstrassCurve.a₃ h)
  · exact j.injective (congrArg WeierstrassCurve.a₄ h)
  · exact j.injective (congrArg WeierstrassCurve.a₆ h)
#print axioms transport_preimage_vertical
end Q484.Crystal
