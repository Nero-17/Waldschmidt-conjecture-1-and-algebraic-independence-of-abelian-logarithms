import Mathlib
namespace Q484.ShiftU4
noncomputable section

def reduceCoords (b N : ℕ) : (Fin b → ℤ) →+ (Fin b → ZMod N) where
  toFun x i := (x i : ZMod N)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem reduceCoords_surjective (b N : ℕ) : Function.Surjective (reduceCoords b N) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x, funext hx⟩

theorem reduceCoords_kernel (b N : ℕ) (x : Fin b → ℤ) :
    x ∈ (reduceCoords b N).ker ↔ ∃ y : Fin b → ℤ, x = N • y := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have hd (i : Fin b) : (N : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose y hy using hd
    exact ⟨y, funext fun i => by simpa only [Pi.smul_apply, nsmul_eq_mul] using hy i⟩
  · rintro ⟨y,rfl⟩
    ext i
    change (((N • y) i : ℤ) : ZMod N) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

def integralPart {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) : AddSubgroup (Fin b → ℤ) :=
  W.toAddSubgroup.comap
    { toFun := fun x i => (x i : ℚ)
      map_zero' := by ext i; simp
      map_add' := by intros; ext i; simp }

def coordEquiv (b N : ℕ) :
    ((Fin b → ℤ) ⧸ (reduceCoords b N).ker) ≃+ (Fin b → ZMod N) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (reduceCoords b N) (reduceCoords_surjective b N)

theorem shiftU4Index {b N : ℕ} (W : Submodule ℚ (Fin b → ℚ))
    (S : AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b N).ker)) :
    let quotientImage := (integralPart W).map (QuotientAddGroup.mk' (reduceCoords b N).ker)
    let reduced := (integralPart W).map (reduceCoords b N)
    quotientImage.map (coordEquiv b N).toAddMonoidHom = reduced ∧
    (∀ y, y ∈ reduced ↔ ∃ x : Fin b → ℤ, (fun i => (x i : ℚ)) ∈ W ∧
      (fun i => (x i : ZMod N)) = y) ∧
    Nat.card ((Fin b → ZMod N) ⧸ (S.map (coordEquiv b N).toAddMonoidHom ⊔ reduced)) =
      (S ⊔ quotientImage).index := by
  intro quotientImage reduced
  have him : quotientImage.map (coordEquiv b N).toAddMonoidHom = reduced := by
    unfold quotientImage
    rw [AddSubgroup.map_map]
    rfl
  refine ⟨him, fun _ => Iff.rfl, ?_⟩
  rw [← AddSubgroup.index_eq_card, ← him, ← AddSubgroup.map_sup]
  exact AddSubgroup.index_map_equiv _ (coordEquiv b N)

#print axioms shiftU4Index
end
end Q484.ShiftU4
