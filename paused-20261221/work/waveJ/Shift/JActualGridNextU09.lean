import JXShiftSample
namespace JTShiftGeom
variable {R V S : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def actualShear (u : V) : (R × V × S) ≃ (R × V × S) where
  toFun p := (p.1, p.2.1 + p.1 • u, p.2.2)
  invFun p := (p.1, p.2.1 - p.1 • u, p.2.2)
  left_inv := by rintro ⟨x,v,s⟩; simp
  right_inv := by rintro ⟨x,v,s⟩; simp

theorem actualShear_trans (u w : V) :
    (actualShear (R := R) (S := S) u).trans (actualShear w) = actualShear (u + w) := by
  apply Equiv.ext
  rintro ⟨x,v,s⟩
  change (x, v + x • u + x • w, s) = (x, v + x • (u+w), s)
  rw [smul_add, add_assoc]

def actualSampleShear (u : V) : (R × V × S) ≃ (R × V) × S :=
  (actualShear u).trans (Equiv.prodAssoc R V S).symm

theorem actual_two_shear_good [Fintype R] [Fintype V] [Fintype S]
    [DecidableEq R] [DecidableEq V] (u₁ u₂ : V) (b₁ b₂ : Finset (R × V))
    (h : (b₁.card + b₂.card) * Fintype.card S < Fintype.card (R × V × S)) :
    ∃ (x : R) (v : V) (s : S),
      (x, v + x • u₁) ∉ b₁ ∧ (x, v + x • u₂) ∉ b₂ ∧
      (actualSampleShear u₁).symm ((x, v + x • u₁), s) = (x, v, s) ∧
      (actualSampleShear u₂).symm ((x, v + x • u₂), s) = (x, v, s) := by
  obtain ⟨⟨x,v,s⟩, h₁, h₂⟩ :=
    two_shift_good (actualSampleShear (S := S) u₁) (actualSampleShear u₂) b₁ b₂ h
  exact ⟨x,v,s,h₁,h₂,(actualSampleShear u₁).symm_apply_apply (x,v,s),
    (actualSampleShear u₂).symm_apply_apply (x,v,s)⟩
end JTShiftGeom
