import U11RadDerivative

namespace Q484.Mixed
open Polynomial IsDiscreteValuationRing IsLocalRing Module
open scoped Classical

private theorem u11SumMinBound {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (t : Finset ℕ) (f : ℕ → S)
    (hn : ∀ i ∈ t, f i ≠ 0)
    (hinj : ∀ i ∈ t, ∀ j ∈ t, u11DvrOrd (f i) = u11DvrOrd (f j) → i = j)
    (k : ℕ) (hk : k ∈ t) :
    u11DvrOrd (∑ i ∈ t, f i) ≤ u11DvrOrd (f k) := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t (fun j => addVal S (f j)) ⟨k,hk⟩
  have htop : addVal S (f i) ≠ ⊤ := mt addVal_eq_top_iff.mp (hn i hi)
  have hrest : ∀ u : Finset ℕ, u ⊆ t.erase i →
      addVal S (f i) < addVal S (∑ j ∈ u, f j) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, addVal_zero]
      exact lt_top_iff_ne_top.mpr htop
    | @insert j u hj ih =>
      intro hu
      obtain ⟨hne,hjmem⟩ := Finset.mem_erase.mp (hu (Finset.mem_insert_self j u))
      have hlt : addVal S (f i) < addVal S (f j) := by
        refine lt_of_le_of_ne (hmin j hjmem) ?_
        intro heq
        exact hne (hinj i hi j hjmem (congrArg ENat.toNat heq)).symm
      rw [Finset.sum_insert hj]
      exact lt_of_lt_of_le (lt_min hlt (ih ((Finset.subset_insert _ _).trans hu)))
        addVal_add
  have hle : addVal S (∑ j ∈ t, f j) ≤ addVal S (f i) := by
    by_contra! h
    let b := ∑ j ∈ t.erase i, f j
    have hneg : addVal S b ≤ addVal S (-b) := addVal_le_iff_dvd.mpr (dvd_neg.mpr dvd_rfl)
    have hbad := lt_of_lt_of_le (lt_min h ((hrest _ (Finset.Subset.refl _)).trans_le hneg))
      (addVal_add (a := ∑ j ∈ t, f j) (b := -b))
    have hid : (∑ j ∈ t, f j) + -b = f i := by
      rw [← Finset.add_sum_erase t f hi]
      exact add_neg_cancel_right _ _
    rw [hid] at hbad
    exact lt_irrefl _ hbad
  exact ENat.toNat_le_toNat (hle.trans (hmin k hk)) (mt addVal_eq_top_iff.mp (hn k hk))

set_option maxHeartbeats 1600000 in
theorem u11RadDvrBound
    (R K S L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [CharZero R] [CharZero S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra R S] [Module.IsTorsionFree R S]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (x : S) (hx : Irreducible x) (hgen : Algebra.adjoin R {x} = ⊤)
    (hfield : Algebra.adjoin K {algebraMap S L x} = ⊤)
    (he : 0 < (minpoly R x).natDegree)
    (hscale : ∀ a : R, a ≠ 0 → u11DvrOrd (algebraMap R S a) =
      (minpoly R x).natDegree * u11DvrOrd a)
    (n : ℕ) (hn : 0 < n) (hen : (minpoly R x).natDegree ∣ n) :
    let e := (minpoly R x).natDegree
    let d := (Module.length S (S ⧸ differentIdeal R S)).toNat
    d ≤ e - 1 + e * u11DvrOrd (e : R) ∧ d ≤ e - 1 + e * u11DvrOrd (n : R) := by
  intro e d
  let f := minpoly R x
  let a := fun i : ℕ => ((i+1 : ℕ) : R) * f.coeff (i+1)
  let term := fun i : ℕ => algebraMap R S (a i) * x^i
  let t := (Finset.range e).filter fun i => term i ≠ 0
  obtain ⟨_, _, _, _, hlt, hlast, hne, hv, hlead, hsum⟩ :=
    u11RadDerivative R K S L x hx hgen hfield he hscale
  have hmod (j : ℕ) (hj : j ∈ t) : u11DvrOrd (term j) % e = j := by
    have hval : u11DvrOrd (term j) = j + e * u11DvrOrd (a j) := hv j hj
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show j < e from hlt j hj)]
  have hbound : d ≤ e - 1 + e * u11DvrOrd (e : R) := by
    calc
      d = u11DvrOrd (∑ i ∈ t, term i) := hsum
      _ ≤ u11DvrOrd (term (e-1)) := u11SumMinBound t term hne
        (fun i hi j hj hij => (hmod i hi).symm.trans
          ((congrArg (fun z => z % e) hij).trans (hmod j hj))) _ hlast
      _ = e - 1 + e * u11DvrOrd (a (e-1)) := hv _ hlast
      _ = e - 1 + e * u11DvrOrd (e : R) := by
        rw [show u11DvrOrd (a (e-1)) = u11DvrOrd (e : R) from hlead]
  have hmono : u11DvrOrd (e : R) ≤ u11DvrOrd (n : R) :=
    ENat.toNat_le_toNat (addVal_le_iff_dvd.mpr (show (e : R) ∣ (n : R) from Nat.cast_dvd_cast hen))
      (mt addVal_eq_top_iff.mp (Nat.cast_ne_zero.mpr hn.ne'))
  exact ⟨hbound, hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left e hmono) _)⟩

#print axioms u11RadDvrBound
end Q484.Mixed
