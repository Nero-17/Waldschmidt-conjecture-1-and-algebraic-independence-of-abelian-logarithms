import Q484.Curve.SectionTwelveDivisorDenseN7

namespace Q484.Curve

/-- The subgroup of degree-zero divisors is presented by its membership test.
Only classes of individual point differences need to be identified. -/
theorem sectionTwelveDivisorEvaluate23 {X J : Type*} [AddCommGroup J]
    (a : X → J) (o : X) (D : AddSubgroup (X →₀ ℤ))
    (degree : ∀ d, d ∈ D ↔ d.sum (fun _ n => n) = 0)
    (principal : AddSubgroup D) (e : (D ⧸ principal) ≃+ J)
    (delta : X → D)
    (points : ∀ x, (delta x).val = Finsupp.single x 1 - Finsupp.single o 1)
    (normalize : ∀ x, e (QuotientAddGroup.mk (delta x)) = a x - a o)
    (d : D) :
    d.val.sum (fun x n => n • a x) = e (QuotientAddGroup.mk d) := by
  classical
  have zero : (∑ x ∈ d.val.support, d.val x) = 0 := (degree d.val).mp d.property
  have decomp : (∑ x ∈ d.val.support, d.val x • delta x) = d := by
    apply Subtype.ext
    change D.subtype (∑ x ∈ d.val.support, d.val x • delta x) = d.val
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ x ∈ d.val.support, d.val x • (delta x).val) = d.val
    simp only [points, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, zero, zero_smul, sub_zero]
    ext y
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ h
      simp [Finsupp.single_apply, h, Ne.symm h]
    · intro h
      have hy : d.val y = 0 := not_ne_iff.mp (fun hn => h (Finsupp.mem_support_iff.mpr hn))
      simp [hy]
  have h := congrArg (e.toAddMonoidHom.comp (QuotientAddGroup.mk' principal)) decomp
  rw [map_sum] at h
  simp only [map_zsmul] at h
  change (∑ x ∈ d.val.support, d.val x • e (QuotientAddGroup.mk (delta x))) =
    e (QuotientAddGroup.mk d) at h
  simp only [normalize, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, zero, zero_smul, sub_zero] at h
  exact h

#print axioms sectionTwelveDivisorEvaluate23
end Q484.Curve
