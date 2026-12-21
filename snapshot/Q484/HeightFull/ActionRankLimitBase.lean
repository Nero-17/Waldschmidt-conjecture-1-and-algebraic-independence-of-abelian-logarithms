import Q484.HeightFull.ActionRankBaseRing
import Q484.HeightFull.GoodOpenBase

open NumberField Filter Q484.Height
open scoped Classical
namespace Q484.HeightFull
noncomputable section

abbrev actionRankIndex (K : Type) [Field K] [NumberField K] := Finset {x : 𝓞 K // x ≠ 0}

variable {K : Type} [Field K] [NumberField K]

def actionRankDen (d : actionRankIndex K) : 𝓞 K := ∏ x ∈ d, x.val

theorem actionRankDen_ne (d : actionRankIndex K) : actionRankDen d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x _ => x.property

abbrev actionRankRing (d : actionRankIndex K) := Localization.Away (actionRankDen d)

def actionRankIn (d : actionRankIndex K) : actionRankRing d →+* K :=
  goodOpenGeneric (actionRankDen d) (actionRankDen_ne d)

theorem actionRankIn_base (d : actionRankIndex K) (x : 𝓞 K) :
    actionRankIn d (algebraMap (𝓞 K) (actionRankRing d) x) = algebraMap (𝓞 K) K x := by
  simp only [actionRankIn, goodOpenGeneric, IsLocalization.Away.lift_eq]

theorem actionRankIn_injective (d : actionRankIndex K) : Function.Injective (actionRankIn d) := by
  letI : Algebra (actionRankRing d) K := (actionRankIn d).toAlgebra
  obtain ⟨_, hd, hf⟩ := actionRankBaseRing (actionRankDen d) (actionRankDen_ne d)
    (actionRankRing d) (actionRankIn_base d)
  exact IsFractionRing.injective (actionRankRing d) K

variable {d e f : actionRankIndex K}

theorem actionRankDen_unit (h : d ≤ e) :
    IsUnit (algebraMap (𝓞 K) (actionRankRing e) (actionRankDen d)) := by
  have hd : actionRankDen d ∣ actionRankDen e := by
    refine ⟨∏ x ∈ e \ d, x.val, ?_⟩
    unfold actionRankDen
    rw [mul_comm, Finset.prod_sdiff h]
  exact isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)

def actionRankTransition (h : d ≤ e) : actionRankRing d →+* actionRankRing e :=
  IsLocalization.Away.lift (actionRankDen d) (actionRankDen_unit h)

theorem actionRankIn_transition (h : d ≤ e) :
    (actionRankIn e).comp (actionRankTransition h) = actionRankIn d := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actionRankDen d))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actionRankTransition, IsLocalization.Away.lift_eq,
    actionRankIn_base]

theorem actionRankIn_transition_apply (h : d ≤ e) (x : actionRankRing d) :
    actionRankIn e (actionRankTransition h x) = actionRankIn d x :=
  DFunLike.congr_fun (actionRankIn_transition h) x

theorem actionRankTransition_id (d : actionRankIndex K) :
    actionRankTransition (le_refl d) = RingHom.id (actionRankRing d) :=
  RingHom.ext fun x => actionRankIn_injective d (actionRankIn_transition_apply _ x)

theorem actionRankTransition_comp (h : d ≤ e) (k : e ≤ f) :
    (actionRankTransition k).comp (actionRankTransition h) = actionRankTransition (h.trans k) := by
  apply RingHom.ext
  intro x
  apply actionRankIn_injective f
  simp only [RingHom.comp_apply, actionRankIn_transition_apply]

theorem actionRankEventualUnit (x : 𝓞 K) (hx : x ≠ 0) :
    ∀ᶠ d : actionRankIndex K in atTop, IsUnit (algebraMap (𝓞 K) (actionRankRing d) x) := by
  filter_upwards [eventually_ge_atTop ({⟨x,hx⟩} : actionRankIndex K)] with d hd
  have hm : (⟨x,hx⟩ : {y : 𝓞 K // y ≠ 0}) ∈ d := hd (Finset.mem_singleton_self _)
  have hv : x ∣ actionRankDen d := Finset.dvd_prod_of_mem (fun y => y.val) hm
  exact isUnit_of_dvd_unit (map_dvd _ hv) (IsLocalization.Away.algebraMap_isUnit _)

theorem actionRankEventualRep (z : K) :
    ∀ᶠ d : actionRankIndex K in atTop, ∃ x : actionRankRing d, actionRankIn d x = z := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
  filter_upwards [actionRankEventualUnit b (nonZeroDivisors.ne_zero hb)] with d hu
  obtain ⟨u,hu⟩ := hu
  refine ⟨algebraMap (𝓞 K) (actionRankRing d) a * ↑(u⁻¹), ?_⟩
  rw [map_mul, actionRankIn_base, ← actionRankIn_base d b, ← hu]
  exact (eq_div_iff (u.isUnit.map (actionRankIn d)).ne_zero).mpr
    (by rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one])

theorem actionRankEventualEq (x : actionRankRing d) (y : actionRankRing e)
    (h : actionRankIn d x = actionRankIn e y) :
    ∀ᶠ f : actionRankIndex K in atTop, ∃ (hd : d ≤ f) (he : e ≤ f),
      actionRankTransition hd x = actionRankTransition he y := by
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop e] with f hd he
  refine ⟨hd, he, actionRankIn_injective f ?_⟩
  rw [actionRankIn_transition_apply, actionRankIn_transition_apply, h]

#print axioms actionRankEventualRep
#print axioms actionRankEventualEq
end
end Q484.HeightFull
