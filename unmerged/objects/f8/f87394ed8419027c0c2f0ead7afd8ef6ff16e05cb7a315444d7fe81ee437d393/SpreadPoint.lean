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

end Q484.Height
