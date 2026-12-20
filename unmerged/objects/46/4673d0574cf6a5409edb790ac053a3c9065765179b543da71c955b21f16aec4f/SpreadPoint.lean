import Q484.HeightFull.CoordPoint

open CategoryTheory AlgebraicGeometry NumberField
namespace Q484.Height
variable {K : Type} [Field K] [NumberField K]

theorem spread_coord {A : Type} [CommRing A] (a : 𝓞 K →+* A) (ha : a.FiniteType)
    (x : A →+* K) (hx : ∀ r : 𝓞 K, x (a r) = r) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ {O H : Type} [CommRing O] [Field H]
      (base : 𝓞 K →+* O) (j : O →+* H) (k : K →+* H),
      Function.Injective j → (∀ r : 𝓞 K, j (base r) = k r) → IsUnit (n : O) →
      ∃ y : A →+* O, y.comp a = base ∧ j.comp y = k.comp x := by
  classical
  let _ := a.toAlgebra
  have hfin : Algebra.FiniteType (𝓞 K) A := ha
  obtain ⟨s, hs⟩ := hfin.out
  have hden (z : A) : ∃ m : ℕ, m ≠ 0 ∧ ∃ c : 𝓞 K, (m : K) * x z = c := by
    obtain ⟨m, hm, c, hc, _⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (x z)
    exact (show ∃ m : ℕ, m ≠ 0 ∧ ∃ c : 𝓞 K, (m : K) * x z = c from ⟨m, hm, c, hc⟩)
  choose d hd b hb using hden
  refine ⟨∏ z ∈ s, d z, Finset.prod_ne_zero_iff.mpr (fun z _ => hd z), ?_⟩
  intro O H _ _ base j k hj compat hn
  have hmem (z : A) : k (x z) ∈ j.range := by
    have hz : z ∈ Algebra.adjoin (𝓞 K) (s : Set A) := by rw [hs]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      have hu : IsUnit (d z : O) := isUnit_of_dvd_unit
        (map_dvd (Nat.castRingHom O) (Finset.dvd_prod_of_mem d hz)) hn
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      refine ⟨base (b z) * u, ?_⟩
      rw [map_mul, compat, ← hb, map_mul, map_natCast, mul_comm _ (k (x z)),
        mul_assoc, ← map_natCast j, ← map_mul, hu, map_one, mul_one]
    | algebraMap r =>
      change k (x (a r)) ∈ j.range
      exact ⟨base r, by rw [compat, hx]⟩
    | add a b _ _ ha hb => rw [map_add, map_add]; exact j.range.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul, map_mul]; exact j.range.mul_mem ha hb
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let y := e.symm.toRingHom.comp ((k.comp x).codRestrict j.range hmem)
  have he (z : A) : j (y z) = k (x z) :=
    congrArg (fun t : j.range => (t : H)) (e.apply_symm_apply ⟨_, hmem z⟩)
  refine ⟨y, RingHom.ext fun r => hj ?_, RingHom.ext he⟩
  rw [RingHom.comp_apply, he, hx, compat]

theorem spread_point_affine {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of (𝓞 K))) [LocallyOfFiniteType f]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ {O H : Type} [CommRing O] [Field H]
      (base : 𝓞 K →+* O) (j : O →+* H) (k : K →+* H),
      Function.Injective j → (∀ r : 𝓞 K, j (base r) = k r) → IsUnit (n : O) →
      ∃ y : Spec (.of O) ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom base) ∧
        Spec.map (CommRingCat.ofHom j) ≫ y = Spec.map (CommRingCat.ofHom k) ≫ x := by
  have ha : (coordMap f).FiniteType := by
    have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (coordMap f))) := by
      rw [coordMap_spec]
      infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
    exact h
  let b := Spec.preimage (x ≫ X.isoSpec.hom)
  have hb : Spec.map b = x ≫ X.isoSpec.hom := Spec.map_preimage _
  have hw : CommRingCat.ofHom (coordMap f) ≫ b = CommRingCat.ofHom (algebraMap (𝓞 K) K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, coordMap_spec, hb, Category.assoc, Iso.hom_inv_id_assoc, hx]
  obtain ⟨n, hn, h⟩ := spread_coord (coordMap f) ha b.hom (fun r => ConcreteCategory.congr_hom hw r)
  refine ⟨n, hn, ?_⟩
  intro O H _ _ base j k hj compat hu
  obtain ⟨y, hy, he⟩ := h base j k hj compat hu
  refine ⟨Spec.map (CommRingCat.ofHom y) ≫ X.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, ← coordMap_spec, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hy)
  · have hh : CommRingCat.ofHom y ≫ CommRingCat.ofHom j = b ≫ CommRingCat.ofHom k :=
      CommRingCat.hom_ext he
    rw [← Category.assoc, ← Spec.map_comp, hh, Spec.map_comp, hb, Category.assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem spread_point {X : Scheme.{0}} (f : X ⟶ Spec (.of (𝓞 K))) [LocallyOfFiniteType f]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ {O H : Type} [CommRing O] [Field H]
      (base : 𝓞 K →+* O) (j : O →+* H) (k : K →+* H),
      Function.Injective j → (∀ r : 𝓞 K, j (base r) = k r) → IsUnit (n : O) →
      ∃ y : Spec (.of O) ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom base) ∧
        Spec.map (CommRingCat.ofHom j) ≫ y = Spec.map (CommRingCat.ofHom k) ≫ x := by
  obtain ⟨U, hu, hp, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x (⊥ : PrimeSpectrum K) ∈ (⊤ : X.Opens) from trivial)
  have hr : Set.range x ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (⊥ : PrimeSpectrum K)]
    exact hp
  let b := IsOpenImmersion.lift U.ι x hr
  have hb : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine U.toScheme := hu
  obtain ⟨n, hn, h⟩ := spread_point_affine (U.ι ≫ f) b (by rw [← Category.assoc, hb, hx])
  refine ⟨n, hn, ?_⟩
  intro O H _ _ base j k hj compat hu
  obtain ⟨y, hy, he⟩ := h base j k hj compat hu
  exact ⟨y ≫ U.ι, by rw [Category.assoc, hy], by rw [← Category.assoc, he, Category.assoc, hb]⟩

open IsLocalRing

theorem spread_point_outside {X : Scheme.{0}} (f : X ⟶ Spec (.of (𝓞 K))) [LocallyOfFiniteType f]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ ∀ l : ℕ, l.Prime → l ∉ S →
      ∀ {O H : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] [Field H]
      (base : 𝓞 K →+* O) (j : O →+* H) (k : K →+* H),
      Function.Injective j → (∀ r : 𝓞 K, j (base r) = k r) → 
      ∃ y : Spec (.of O) ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom base) ∧
        Spec.map (CommRingCat.ofHom j) ≫ y = Spec.map (CommRingCat.ofHom k) ≫ x := by
  obtain ⟨n, hn, h⟩ := spread_point f x hx
  refine ⟨n.primeFactors, fun l hl => (Nat.mem_primeFactors.mp hl).1, ?_⟩
  intro l hl hs O H _ _ _ _ base j k hj compat
  refine h base j k hj compat ?_
  by_contra hu
  have hz := (residue_eq_zero_iff (R := O) (x := (n : O))).mpr hu
  rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField O) l] at hz
  exact hs (Nat.mem_primeFactors.mpr ⟨hl, hz, hn⟩)

end Q484.Height
