import Q484.HeightFull.MarkedUnitNormalize

namespace Q484.Height.MarkedUnit
variable {G : Type*} [AddCommGroup G]

def validPair (S : Finset G) (x y : G) : Prop :=
  x ∉ S ∧ y ∉ S ∧ x + y ∉ S

theorem triple_choice_finset (S D : Finset G) (u v q : G)
    (hu : u ∉ S) (hv : v ∉ S) (hq : q ∉ S) (ht : u + v + q ∉ S)
    (hD : ∀ d ∈ D, d ∉ S ∧ q - d ∉ S) (hc : 2 * S.card < D.card) :
    ∃ d ∈ D, validPair S d (q-d) ∧ validPair S u d ∧
      validPair S v (q-d) ∧ validPair S (u+d) (v+(q-d)) := by
  classical
  have bound : ((S.image (fun s => s-u)) ∪ (S.image (fun s => v+q-s))).card < D.card := by
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    rw [two_mul] at hc
    exact lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le Finset.card_image_le) hc
  obtain ⟨d,hd,hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  have h₁ : u+d ∉ S := by
    intro h
    exact hbad (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,by abel⟩))
  have h₂ : v+(q-d) ∉ S := by
    intro h
    exact hbad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,by abel⟩))
  obtain ⟨ha,hb⟩ := hD d hd
  exact ⟨d,hd,⟨ha,hb,by rwa [show d+(q-d) = q by abel]⟩,⟨hu,ha,h₁⟩,⟨hv,hb,h₂⟩,
    ⟨h₁,h₂,by rwa [show u+d+(v+(q-d)) = u+v+q by abel]⟩⟩

theorem triple_choice (u v q : G) (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0)
    (ht : u+v+q ≠ 0) (d : Fin 3 → G) (hinj : Function.Injective d)
    (ha : ∀ i, d i ≠ 0) (hb : ∀ i, d i ≠ q) :
    ∃ i, validPair {0} (d i) (q-d i) ∧ validPair {0} u (d i) ∧
      validPair {0} v (q-d i) ∧ validPair {0} (u+d i) (v+(q-d i)) := by
  classical
  obtain ⟨a,had,h⟩ := triple_choice_finset {0} (Finset.univ.image d) u v q
    (by simpa using hu) (by simpa using hv) (by simpa using hq) (by simpa using ht)
    (by
      intro a h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      simp [ha i, sub_eq_zero, (hb i).symm])
    (by rw [Finset.card_image_of_injective _ hinj]; simp)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp had
  exact ⟨i,h⟩

#print axioms triple_choice
end Q484.Height.MarkedUnit
