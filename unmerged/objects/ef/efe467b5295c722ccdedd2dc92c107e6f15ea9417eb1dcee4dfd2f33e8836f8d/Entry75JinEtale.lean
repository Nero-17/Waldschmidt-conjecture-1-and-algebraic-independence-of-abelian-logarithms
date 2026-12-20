import Q484.Division.Normalization
import Q484.Division.Inertia
namespace Q484.JointCrystal
open NumberField Q484.Division Algebra.FormallyUnramified
set_option maxHeartbeats 2200000
variable {K D : Type} [Field K] [Field D] [NumberField K] [NumberField D] [Algebra K D]

theorem entry75JinIndex (v : Ideal (𝓞 K)) [v.IsMaximal]
    (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v] (h : v.ramificationIdx' w = 1) :
    let := Localization.AtPrime.algebraOfLiesOver v w
    Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  let := Localization.AtPrime.algebraOfLiesOver v w
  have : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  have hu : Algebra.IsUnramifiedAt (𝓞 K) w := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v w (NeZero.ne v)] at h
    exact Ideal.ramificationIdx_eq_one_iff.mp h
  have : Algebra.FinitePresentation (𝓞 K) (𝓞 D) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have ht : Algebra.IsEtaleAt (𝓞 K) w := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat w
  exact Algebra.FormallyEtale.of_restrictScalars (R:=𝓞 K)

theorem entry75JinSep {R S B : Type} [CommRing R] [CommRing S] [CommRing B] [IsDomain B]
    [Algebra R S] [Algebra R B] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (f g : S →ₐ[R] B) (p : Ideal B) [p.IsPrime] (h : ∀ x, f x - g x ∈ p) :
    f = g := by
  have he : 1 - equalizerIdempotent f g ∈ p := by
    have hle : Ideal.span {1 - equalizerIdempotent f g} ≤ p := by
      rw [span_equalizerIdempotent_one_sub_eq]
      exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  have hn : equalizerIdempotent f g ≠ 0 := by
    intro hz
    rw [hz, sub_zero] at he
    exact (inferInstance : p.IsPrime).ne_top (p.eq_top_iff_one.mpr he)
  exact AlgHom.ext fun x => mul_right_cancel₀ hn (apply_mul_equalizerIdempotent f g x)
#print axioms entry75JinIndex
#print axioms entry75JinSep

theorem entry75JinLift (w : Ideal (𝓞 D)) [w.IsMaximal]
    (σ : D ≃ₐ[K] D) (hσ : ∀ x : 𝓞 D, σ • x - x ∈ w) :
    ∃ ρ : Localization.AtPrime w →ₐ[𝓞 K] Localization.AtPrime w,
      (∀ x : 𝓞 D, ρ (algebraMap (𝓞 D) (Localization.AtPrime w) x) =
        algebraMap (𝓞 D) (Localization.AtPrime w) (σ • x)) ∧
      ∀ x, ρ x - x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime w) := by
  let a : (𝓞 D) →ₐ[𝓞 K] (𝓞 D) :=
    { MulSemiringAction.toRingHom (D ≃ₐ[K] D) (𝓞 D) σ with
      commutes' := fun x => RingOfIntegers.ext (σ.commutes (x : K)) }
  let f := (IsScalarTower.toAlgHom (𝓞 K) (𝓞 D) (Localization.AtPrime w)).comp
    a
  have hf : ∀ y : w.primeCompl, IsUnit (f y) := by
    intro y
    apply (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w (σ • y.val)).mpr
    intro hy
    apply y.property
    simpa using w.sub_mem hy (hσ y)
  let ρ : Localization.AtPrime w →ₐ[𝓞 K] Localization.AtPrime w :=
    IsLocalization.liftAlgHom (f := f) hf
  have he (x : 𝓞 D) : ρ (algebraMap (𝓞 D) (Localization.AtPrime w) x) =
      algebraMap (𝓞 D) (Localization.AtPrime w) (σ • x) := by
    rw [show ρ = IsLocalization.liftAlgHom (f:=f) hf from rfl,
      IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  refine ⟨ρ,he,?_⟩
  let p := IsLocalRing.maximalIdeal (Localization.AtPrime w)
  have same : (Ideal.Quotient.mk p).comp ρ.toRingHom = Ideal.Quotient.mk p := by
    apply IsLocalization.ringHom_ext w.primeCompl
    ext x
    change Ideal.Quotient.mk p (ρ (algebraMap (𝓞 D) (Localization.AtPrime w) x)) = _
    rw [he]
    apply Ideal.Quotient.eq.mpr
    change algebraMap (𝓞 D) (Localization.AtPrime w) (σ • x) -
      algebraMap (𝓞 D) (Localization.AtPrime w) x ∈ p
    rw [← map_sub]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ w _).mpr (hσ x)
  exact fun x => Ideal.Quotient.eq.mp (DFunLike.congr_fun same x)
#print axioms entry75JinLift

def jinChartValue (K : Type) [Field K] [NumberField K] [Algebra K D] (w : Ideal (𝓞 D)) [w.IsMaximal]
    (x : Localization.AtPrime w) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra (𝓞 K) S) (_ : Algebra.EssFiniteType (𝓞 K) S)
    (_ : Algebra.FormallyUnramified (𝓞 K) S) (f : S →ₐ[𝓞 K] Localization.AtPrime w), x ∈ Set.range f

theorem entry75JinEtale [IsGalois K D] (v : Ideal (𝓞 K)) [v.IsMaximal]
    (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v]
    (gen : ∀ x : 𝓞 D, ∃ a b : Localization.AtPrime w, jinChartValue K w a ∧
      jinChartValue K w b ∧ b ≠ 0 ∧ algebraMap (𝓞 D) (Localization.AtPrime w) x * b = a) :
    let := Localization.AtPrime.algebraOfLiesOver v w
    Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  apply entry75JinIndex v w
  apply ramificationIdx_one_of_inertia K D v w
  intro σ hσ
  obtain ⟨ρ,he,hr⟩ := entry75JinLift w σ hσ
  have fixed (x) (hx : jinChartValue K w x) : ρ x = x := by
    obtain ⟨S,_,_,_,_,f,z,rfl⟩ := hx
    exact DFunLike.congr_fun (entry75JinSep (ρ.comp f) f _ (fun z => hr (f z))) z
  have fixint (x : 𝓞 D) : σ • x = x := by
    obtain ⟨a,b,ha,hb,hne,eq⟩ := gen x
    apply IsLocalization.injective (Localization.AtPrime w) w.primeCompl_le_nonZeroDivisors
    apply mul_right_cancel₀ hne
    have h := congrArg ρ eq
    rw [map_mul,he,fixed b hb,fixed a ha] at h
    exact h.trans eq.symm
  intro y
  obtain ⟨x,z,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 D) y
  rw [map_div₀]
  exact congrArg₂ (· / ·) (congrArg (fun t : 𝓞 D => (t : D)) (fixint x))
    (congrArg (fun t : 𝓞 D => (t : D)) (fixint z))
#print axioms entry75JinEtale
end Q484.JointCrystal
