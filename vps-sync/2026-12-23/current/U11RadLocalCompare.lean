import Mathlib

namespace Q484.Mixed
open NumberField

private theorem u11_compare_aux {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (v : Ideal A) [v.IsPrime] (w : Ideal B) [w.IsPrime] [w.LiesOver v]
    (S : Type*) [CommRing S] [Algebra B S] [Algebra (Localization.AtPrime v) S]
    [IsLocalization (Algebra.algebraMapSubmonoid B v.primeCompl) S]
    (compat : ∀ a : A, algebraMap B S (algebraMap A B a) =
      algebraMap (Localization.AtPrime v) S (algebraMap A (Localization.AtPrime v) a)) :
    letI := Localization.AtPrime.algebraOfLiesOver v w
    ∃ (p : Ideal S) (hp : p.IsPrime), letI := hp; p.comap (algebraMap B S) = w ∧
      ∃ e : Localization.AtPrime p ≃ₐ[Localization.AtPrime v] Localization.AtPrime w,
        ∀ x : B, e (algebraMap S (Localization.AtPrime p) (algebraMap B S x)) =
          algebraMap B (Localization.AtPrime w) x := by
  letI := Localization.AtPrime.algebraOfLiesOver v w
  let p := w.map (algebraMap B S)
  haveI hp : p.IsPrime := IsLocalization.AtPrime.isPrime_map_of_liesOver B v S w
  have hcon : p.comap (algebraMap B S) = w :=
    IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid B v.primeCompl) S (show w.IsPrime from inferInstance)
      (Ideal.disjoint_primeCompl_of_liesOver w v)
  let T := Localization.AtPrime p
  let W := Localization.AtPrime w
  let R := Localization.AtPrime v
  haveI : IsLocalization.AtPrime T w := by
    have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid B v.primeCompl) T p
    have transport (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (eq : P = Q)
        (loc : IsLocalization.AtPrime T P) : IsLocalization.AtPrime T Q := by
      subst Q
      exact loc
    exact transport (p.under B) w hcon h
  let e := IsLocalization.algEquiv w.primeCompl T W
  have hbase : e.toRingEquiv.toRingHom.comp (algebraMap R T) = algebraMap R W := by
    apply IsLocalization.ringHom_ext v.primeCompl
    apply RingHom.ext
    intro a
    change e (algebraMap R T (algebraMap A R a)) = algebraMap R W (algebraMap A R a)
    rw [IsScalarTower.algebraMap_apply R S T, ← compat,
      ← IsScalarTower.algebraMap_apply B S T, e.commutes,
      ← IsScalarTower.algebraMap_apply A R W, ← IsScalarTower.algebraMap_apply A B W]
  let E : T ≃ₐ[R] W := { e.toRingEquiv with commutes' := fun r => DFunLike.congr_fun hbase r }
  refine ⟨p,hp,hcon,E,?_⟩
  intro x
  rw [← IsScalarTower.algebraMap_apply B S T]
  exact e.commutes x

section
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (v : Ideal (𝓞 K)) [v.IsMaximal] (w : Ideal (𝓞 L)) [w.IsMaximal] [w.LiesOver v]
    [Algebra (Localization.AtPrime v) L] [IsScalarTower (𝓞 K) (Localization.AtPrime v) L]

noncomputable def u11_integer_map :
    𝓞 L →+* integralClosure (Localization.AtPrime v) L where
  toFun x := ⟨algebraMap (𝓞 L) L x,
    IsIntegral.tower_top (R := 𝓞 K)
      ((IsIntegralClosure.isIntegral_iff (A := 𝓞 L) (R := 𝓞 K) (B := L)).mpr ⟨x,rfl⟩)⟩
  map_one' := Subtype.ext (map_one (algebraMap (𝓞 L) L))
  map_zero' := Subtype.ext (map_zero (algebraMap (𝓞 L) L))
  map_mul' x y := Subtype.ext (map_mul (algebraMap (𝓞 L) L) x y)
  map_add' x y := Subtype.ext (map_add (algebraMap (𝓞 L) L) x y)

set_option maxHeartbeats 1600000 in
theorem u11_rad_local_compare :
    letI := Localization.AtPrime.algebraOfLiesOver v w
    let S := integralClosure (Localization.AtPrime v) L
    ∃ (p : Ideal S) (hp : p.IsPrime), letI := hp; p.comap (u11_integer_map v) = w ∧
      ∃ e : Localization.AtPrime p ≃ₐ[Localization.AtPrime v] Localization.AtPrime w,
        ∀ x : 𝓞 L, e (algebraMap S (Localization.AtPrime p) (u11_integer_map v x)) =
          algebraMap (𝓞 L) (Localization.AtPrime w) x := by
  let R := Localization.AtPrime v
  let S := integralClosure R L
  letI : Algebra (𝓞 L) S := (u11_integer_map (L := L) v).toAlgebra
  have compat (a : 𝓞 K) : algebraMap (𝓞 L) S (algebraMap (𝓞 K) (𝓞 L) a) =
      algebraMap R S (algebraMap (𝓞 K) R a) := by
    apply Subtype.ext
    change algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a) =
      algebraMap R L (algebraMap (𝓞 K) R a)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 L) v.primeCompl) S := by
    refine ⟨⟨?_,?_,?_⟩⟩
    · rintro ⟨_,a,ha,rfl⟩
      change IsUnit (algebraMap (𝓞 L) S (algebraMap (𝓞 K) (𝓞 L) a))
      rw [compat]
      exact (IsLocalization.map_units (S := R) (⟨a,ha⟩ : v.primeCompl)).map (algebraMap R S)
    · intro y
      obtain ⟨d,hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
        v.primeCompl (y : L) (show IsIntegral R (y : L) from y.property)
      obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L) (R := 𝓞 K) (B := L)).mp hd
      refine ⟨⟨b,⟨_,d.val,d.property,rfl⟩⟩,?_⟩
      apply Subtype.ext
      change (y : L) * algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) d.val) =
        algebraMap (𝓞 L) L b
      rw [hb, Submonoid.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]
    · intro x y h
      have hxy : x = y := IsIntegralClosure.algebraMap_injective (𝓞 L) (𝓞 K) L
        (congrArg (fun t : S => (t : L)) h)
      exact ⟨1,by rw [hxy]⟩
  exact u11_compare_aux v w S compat

theorem u11_rad_local_model
    (h : ∀ p : Ideal (integralClosure (Localization.AtPrime v) L), ∀ [p.IsPrime],
      Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime p)) :
    letI := Localization.AtPrime.algebraOfLiesOver v w
    Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  letI := Localization.AtPrime.algebraOfLiesOver v w
  obtain ⟨p,hp,_,e,_⟩ := u11_rad_local_compare v w
  letI := hp
  haveI := h p
  exact Algebra.FormallyEtale.of_equiv (A := Localization.AtPrime p) e

end
#print axioms u11_rad_local_compare
#print axioms u11_rad_local_model
end Q484.Mixed
