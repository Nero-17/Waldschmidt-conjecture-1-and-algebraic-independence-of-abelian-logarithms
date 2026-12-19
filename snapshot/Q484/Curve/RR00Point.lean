import Q484.Curve.StollRRFinite
import Q484.Curve.StollResidueParameter

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain Module
open scoped WithZero
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3000000

private theorem rr00Integral {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {p : R} (hp : Irreducible p) (z : L)
    (hz : (stollPrime hp).valuation L z ≤ 1) : ∃ a : R, algebraMap R L a = z := by
  by_cases h : z = 0
  · exact ⟨0, by rw [map_zero,h]⟩
  obtain ⟨a,b,hb',hab⟩ := IsFractionRing.div_surjective R z
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb'
  have ha : a ≠ 0 := by intro e; rw [e,map_zero,zero_div] at hab; exact h hab.symm
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hp
  obtain ⟨n,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hp
  have bn : algebraMap R L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hb
  have e := (eq_div_iff bn).mp hab.symm
  have mul := stollOrd_mul hp (Units.mk0 z h) (Units.mk0 _ bn)
  rw [stollOrd_normalized hp u m (Units.mk0 z h * Units.mk0 _ bn)
        (e.trans (congrArg (algebraMap R L) hu)),
      stollOrd_normalized hp v n (Units.mk0 _ bn) (congrArg (algebraMap R L) hv)] at mul
  have pos : 0 ≤ stollOrd hp (Units.mk0 z h) := by
    change 0 ≤ -WithZero.log ((stollPrime hp).valuation L z)
    exact neg_nonneg.mpr ((WithZero.log_le_iff_le_exp (by simp [h])).mpr (by simpa using hz))
  have nm : n ≤ m := by omega
  refine ⟨u.val * (v⁻¹).val * p^(m-n), ?_⟩
  rw [← hab,eq_div_iff bn,← map_mul,hu,hv]
  congr 1
  calc
    _ = u.val * ((v⁻¹).val * v.val) * p^(m-n+n) := by rw [pow_add]; ring
    _ = _ := by simp [Nat.sub_add_cancel nm]

variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem rr00Point (d : Pts →₀ ℤ) (x : Pts)
    [FiniteDimensional k (stollSections C π irr d)] :
    finrank k (stollSections C π irr (d + Finsupp.single x 1)) ≤
      finrank k (stollSections C π irr d) + 1 := by
  classical
  let D := d + Finsupp.single x 1
  let V := stollSections C π irr d
  let W := stollSections C π irr D
  by_cases sub : W ≤ V
  · exact (Submodule.finrank_mono sub).trans (Nat.le_succ _)
  obtain ⟨f,hf,out⟩ := Set.not_subset.mp (show ¬ (W : Set F) ⊆ V from sub)
  let v := (stollPrime (irr x)).valuation F
  have other (g : F) (hg : g ∈ W) (y : Pts) (hy : y ≠ x) :
      (stollPrime (irr y)).valuation F g ≤ WithZero.exp (d y) := by
    simpa [D,Finsupp.single_apply,hy] using hg y
  have lo : WithZero.exp (d x) < v f := by
    by_contra! h
    apply out
    intro y
    by_cases hy : y = x
    · subst y; exact h
    exact other f hf y hy
  have fn : f ≠ 0 := by intro h; rw [h,map_zero] at lo; exact (not_lt_of_ge zero_le) lo
  have vn : v f ≠ 0 := by simp [fn]
  have hi : v f ≤ WithZero.exp (d x + 1) := by simpa [D] using hf x
  have eq : v f = WithZero.exp (d x + 1) := by
    apply le_antisymm hi
    rw [← WithZero.log_le_iff_le_exp vn] at hi
    have hn := not_le.mpr lo
    rw [← WithZero.log_le_iff_le_exp vn] at hn
    have he : WithZero.log (v f) = d x + 1 := by omega
    rw [← he,WithZero.exp_log vn]
  have bound : W ≤ V ⊔ Submodule.span k {f} := by
    intro g hg
    have ratio : v (g/f) ≤ 1 := by
      rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm vn)),eq]
      simpa [D] using hg x
    obtain ⟨a,ha⟩ := rr00Integral (irr x) (g/f) ratio
    obtain ⟨c,b,hb⟩ := stollResidueParameter C x (π x) (irr x) a
    let j := algebraMap (stollStalk C x) F
    have ep : v (j (π x)) = WithZero.exp (-1) := by
      have nz : j (π x) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr (irr x).ne_zero
      have hp := stollOrd_normalized (irr x) 1 1 (Units.mk0 _ nz) (by simp [j])
      change -WithZero.log (v (j (π x))) = (1 : ℕ) at hp
      have he : WithZero.log (v (j (π x))) = -1 := by omega
      rw [← he,WithZero.exp_log (by simp [nz])]
    have rem : g - c • f ∈ V := by
      intro y
      by_cases hy : y = x
      · subst y
        have h : g - c • f = j (π x) * j b * f := by
          rw [← map_mul,← hb,map_sub,show j a = g/f from ha,sub_mul,div_mul_cancel₀ _ fn,
            Algebra.smul_def,IsScalarTower.algebraMap_apply k (stollStalk C x) F]
        change v _ ≤ _
        rw [h,map_mul,map_mul,ep,eq]
        have le : v (j b) ≤ 1 := (stollPrime (irr x)).valuation_le_one (K := F) b
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le zero_le) zero_le).trans
          (by rw [mul_one,← WithZero.exp_add,show -1 + (d x + 1) = d x by omega])
      exact other _ (W.sub_mem hg (W.smul_mem c hf)) y hy
    have mem : f ∈ Submodule.span k ({f} : Set F) := Submodule.subset_span (by simp)
    exact Submodule.mem_sup.mpr ⟨_,rem,_,Submodule.smul_mem _ c mem,sub_add_cancel _ _⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span k {f})
  rw [finrank_span_singleton fn] at dim
  exact (Submodule.finrank_mono bound).trans (by change _ ≤ finrank k V + 1; omega)

end Q484.Curve
