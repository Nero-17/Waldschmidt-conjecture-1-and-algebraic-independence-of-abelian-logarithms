import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

variable {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (n : ℕ) (ι : K →+ E) (π : E →+ Q)
    (kernel : ∀ x, π x = 0 ↔ ∃ k, ι k = x)
    (onto : Function.Surjective π)
    (divisible : Function.Surjective (fun k : K => n • k))

include kernel onto divisible in
theorem cm_torsion_quotient_surjective :
    Function.Surjective (fun x : {x : E // n • x = 0} =>
      (⟨π x.val, by rw [← map_nsmul, x.property, map_zero]⟩ :
        {q : Q // n • q = 0})) := by
  intro q
  obtain ⟨x, hx⟩ := onto q.val
  obtain ⟨k, hk⟩ := (kernel (n • x)).mp (by rw [map_nsmul, hx, q.property])
  obtain ⟨a, ha⟩ := divisible k
  change n • a = k at ha
  have hzero : π (ι a) = 0 := (kernel _).mpr ⟨a, rfl⟩
  have ht : n • (x - ι a) = 0 := by
    rw [smul_sub, ← map_nsmul, ha, hk, sub_self]
  refine ⟨⟨x - ι a, ht⟩, Subtype.ext ?_⟩
  change π (x - ι a) = q.val
  rw [map_sub, hzero, sub_zero, hx]

noncomputable def cm_torsion_product_of_divisible
    (inj : Function.Injective ι)
    (exactness : ∀ x, π x = 0 ↔ ∃ k, ι k = x)
    (surj : Function.Surjective π)
    (div : Function.Surjective (fun k : K => n • k)) :
    {x : E // n • x = 0} ≃
      ({k : K // n • k = 0} × {q : Q // n • q = 0}) := by
  have lifts : ∀ q : {q : Q // n • q = 0},
      ∃ x : {x : E // n • x = 0}, π x.val = q.val := by
    intro q
    obtain ⟨x, hx⟩ := cm_torsion_quotient_surjective n ι π exactness surj div q
    exact ⟨x, congrArg Subtype.val hx⟩
  choose lift hlift using lifts
  let combine : ({k : K // n • k = 0} × {q : Q // n • q = 0}) →
      {x : E // n • x = 0} := fun z =>
    ⟨ι z.1.val + (lift z.2).val, by
      rw [smul_add, ← map_nsmul, z.1.property, map_zero, zero_add]
      exact (lift z.2).property⟩
  refine (Equiv.ofBijective combine ⟨?_, ?_⟩).symm
  · rintro ⟨k, q⟩ ⟨a, r⟩ h
    have e : ι k.val + (lift q).val = ι a.val + (lift r).val :=
      congrArg Subtype.val h
    have hz (b : K) : π (ι b) = 0 := (exactness _).mpr ⟨b, rfl⟩
    have eq := congrArg π e
    rw [map_add, map_add, hz, hz, hlift, hlift, zero_add, zero_add] at eq
    have qr : q = r := Subtype.ext eq
    subst r
    exact Prod.ext (Subtype.ext (inj (add_right_cancel e))) rfl
  · intro x
    let q : {q : Q // n • q = 0} :=
      ⟨π x.val, by rw [← map_nsmul, x.property, map_zero]⟩
    obtain ⟨k, hk⟩ := (exactness (x.val - (lift q).val)).mp (by
      rw [map_sub, hlift]
      exact sub_self _)
    have ht : n • k = 0 := by
      apply inj
      rw [map_nsmul, hk, smul_sub, x.property, (lift q).property, sub_self, map_zero]
    refine ⟨(⟨k, ht⟩, q), Subtype.ext ?_⟩
    change ι k + (lift q).val = x.val
    rw [hk, sub_add_cancel]

end Q484.JointCrystal
