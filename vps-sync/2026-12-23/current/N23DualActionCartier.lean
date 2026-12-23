import N23ShiftedCurveCartier

namespace Q484.CrystalFull
open Module
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq k]
    (Y : WeierstrassCurve k) [Y.IsElliptic]

theorem n23DualActionCartier {R : Type v} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (α : R) (ns : ∀ z : ℤ, α ≠ (z : R)) (t : ℤ)
    (traceEq : α + dual α = (t : R)) (D : R →+* k)
    (act : R →+* AddMonoid.End Y.toAffine.Point)
    (separableDegree : ∀ f, D (dual f) ≠ 0 →
      Nat.card (act (dual f)).ker = (deg f).toNat) :
    ∃ m : ℤ, ∃ β : R, β = α + (m : R) ∧ β - (m : R) = α ∧
      0 < deg β ∧ deg β = m^2 + t*m + deg α ∧ D (dual β) ≠ 0 ∧
      (∀ x : Y.toAffine.Point, act β x = act α x + m • x) ∧
      Finite (act (dual β)).ker ∧
      Nat.card (act (dual β)).ker = (deg β).toNat ∧
      (Odd (deg β).toNat ∨
        ((∀ z : ℤ, (deg (α + (z : R)) : k) = 0) ∧
          (deg α : k) = 0 ∧ (t : k) = 1 ∧ (m = 0 ∨ m = 1) ∧
          D β = 0 ∧ D (dual β) = 1 ∧
          ∃ a d' : ℕ, 0 < a ∧ Odd d' ∧ (deg β).toNat = 2^a*d' ∧
            (∀ x : Y.toAffine.Point, (2^a : ℕ) • x = 0 → act (dual β) x = 0) ∧
            Nat.card {x : Y.toAffine.Point // (2^a : ℕ) • x = 0} = 2^a ∧
            N23ShiftedCartierFiber Y (act (dual β)).ker a)) := by
  have finiteAt (f : R) (h : D (dual f) ≠ 0) : Finite (act (dual f)).ker := by
    have hf : f ≠ 0 := by
      intro hf
      exact h (by rw [hf,map_zero,map_zero])
    have hp := pos f hf
    apply Nat.finite_of_card_ne_zero
    rw [separableDegree f h]
    omega
  -- Outside the separable locus only the auxiliary subgroup is trivial.
  let S : R → AddSubgroup Y.toAffine.Point :=
    fun f => if D (dual f) ≠ 0 then (act (dual f)).ker else ⊥
  have actual (f : R) (h : D (dual f) ≠ 0) : S f = (act (dual f)).ker :=
    if_pos h
  have fin (f : R) : Finite (S f) := by
    by_cases h : D (dual f) ≠ 0
    · rw [actual f h]
      exact finiteAt f h
    · rw [show S f = ⊥ from if_neg h]
      infer_instance
  have card (f : R) (h : D (dual f) ≠ 0) : Nat.card (S f) = (deg f).toNat := by
    rw [actual f h,separableDegree f h]
  obtain ⟨m,β,shift,undo,positive,formula,sep,count,casesβ⟩ :=
    n23ShiftedCurveCartier Y dual fixInt deg norm pos α ns t traceEq D S fin card
  rw [actual β sep] at count casesβ
  have action (x : Y.toAffine.Point) : act β x = act α x + m • x := by
    rw [shift,map_add,map_intCast] <;> rfl
  refine ⟨m,β,shift,undo,positive,formula,sep,action,finiteAt β sep,count,?_⟩
  rcases casesβ with odd | ⟨allEven,evenα,trace,small,zero,one,a,d',ha,hd,eq,inside,size,fiber⟩
  · exact Or.inl odd
  · exact Or.inr ⟨allEven,evenα,trace,small,zero,one,a,d',ha,hd,eq,
      fun x hx => inside x hx,size,fiber⟩

#print axioms n23DualActionCartier
end
end Q484.CrystalFull
