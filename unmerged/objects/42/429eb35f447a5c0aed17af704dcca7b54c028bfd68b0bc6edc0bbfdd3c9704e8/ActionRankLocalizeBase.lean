import Q484.HeightFull.ActionRankLimitSystem

namespace Q484.HeightFull
open NumberField Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R] [Algebra R K]

theorem actionRankLocalizeBase (a : 𝓞 K) (ha : a ≠ 0) [IsLocalization.Away a R]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    (t : R) (ht : t ≠ 0) :
    ∀ᶠ d : actionRankIndex K in atTop, ∃ f : R →+* actionRankRing d,
      (actionRankIn d).comp f = algebraMap R K ∧ IsUnit (f t) := by
  obtain ⟨_,hd,hf⟩ := actionRankBaseRing a ha R hu
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht
  filter_upwards [actionRankEventualUnit a ha,
    actionRankEventualRep (algebraMap R K t)⁻¹] with d ha' hi
  let f : R →+* actionRankRing d := IsLocalization.Away.lift a ha'
  have he : (actionRankIn d).comp f = algebraMap R K := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,f,IsLocalization.Away.lift_eq,actionRankIn_base,hu]
    rfl
  obtain ⟨y,hy⟩ := hi
  refine ⟨f,he,isUnit_of_mul_eq_one (f t) y ?_⟩
  apply actionRankIn_injective d
  rw [map_mul,hy,map_one,show actionRankIn d (f t) = _ from DFunLike.congr_fun he t,
    mul_inv_cancel₀ hne]

theorem actionRankLocalizeTail (a : 𝓞 K) (ha : a ≠ 0) [IsLocalization.Away a R]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    (t : R) (ht : t ≠ 0) :
    ∃ (d : actionRankIndex K) (f : R →+* actionRankRing d),
      (actionRankIn d).comp f = algebraMap R K ∧ IsUnit (f t) ∧
      ∀ e : actionRankIndex K, ∀ h : d ≤ e,
        (actionRankIn e).comp ((actionRankTransition h).comp f) = algebraMap R K ∧
        IsUnit (((actionRankTransition h).comp f) t) := by
  obtain ⟨d,f,he,ht'⟩ := (actionRankLocalizeBase a ha hu t ht).exists
  refine ⟨d,f,he,ht',fun e h => ⟨?_,ht'.map (actionRankTransition h)⟩⟩
  rw [← RingHom.comp_assoc,actionRankIn_transition,he]

#print axioms actionRankLocalizeTail
end Q484.HeightFull
