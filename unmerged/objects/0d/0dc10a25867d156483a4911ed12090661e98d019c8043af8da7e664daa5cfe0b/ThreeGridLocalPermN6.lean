import Q484.MixedSlots.ThreeGridBox

namespace Q484.MixedSlots
open Matrix
noncomputable section

private theorem localMatrixN6 {d N : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) :
    ∃ M : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ x, M.val.mulVec x = f x := by
  let lin (g : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) :
      (Fin d → ZMod N) →ₗ[ZMod N] (Fin d → ZMod N) :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r x
        change g (r • x) = r • g x
        rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul, map_nsmul] }
  let mat (g : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) := LinearMap.toMatrix' (lin g)
  have act (g : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) (x) :
      (mat g).mulVec x = g x := by
    exact LinearMap.toMatrix'_mulVec (lin g) x
  have inv (g : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) : mat g * mat g.symm = 1 := by
    ext i j
    have h : (mat g * mat g.symm).mulVec (Pi.single j 1) =
        (1 : Matrix (Fin d) (Fin d) (ZMod N)).mulVec (Pi.single j 1) := by
      rw [← mulVec_mulVec, act, act, AddEquiv.apply_symm_apply, one_mulVec]
    rw [mulVec_single_one, mulVec_single_one] at h
    exact congrFun h i
  exact ⟨⟨mat f, mat f.symm, inv f, inv f.symm⟩, act f⟩

theorem threeGridLocalPermN6 {d N : ℕ} [NeZero N] {V J : Type} (places : Finset V)
    (T : V → Type) [∀ v, AddCommGroup (T v)]
    (a b : ∀ v : ↥places, (Fin d → ZMod N) ≃+ T v.val) :
    ∃ (perm : V → Equiv.Perm (J × Multiplicative (Fin d → ZMod N)))
      (linear : V → (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
      (∀ v ∈ places, ∀ i, (perm v i).1 = i.1 ∧
        (perm v i).2.toAdd = (linear v).val.mulVec i.2.toAdd) ∧
      ∀ v : ↥places, ∀ i, b v (perm v.val i).2.toAdd = a v i.2.toAdd := by
  classical
  let f (v : V) : (Fin d → ZMod N) ≃+ (Fin d → ZMod N) :=
    if h : v ∈ places then (a ⟨v,h⟩).trans (b ⟨v,h⟩).symm else AddEquiv.refl _
  choose M hM using fun v => localMatrixN6 (f v)
  let p (v : V) : Equiv.Perm (Multiplicative (Fin d → ZMod N)) :=
    { toFun := fun x => Multiplicative.ofAdd (f v x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((f v).symm x.toAdd)
      left_inv := fun x => (f v).symm_apply_apply x.toAdd
      right_inv := fun x => (f v).apply_symm_apply x.toAdd }
  refine ⟨fun v => Equiv.prodCongr (Equiv.refl J) (p v), M,
    fun v _ i => ⟨rfl, (hM v i.2.toAdd).symm⟩, ?_⟩
  intro v i
  change b v (f v.val i.2.toAdd) = a v i.2.toAdd
  simp [f, v.property]

#print axioms threeGridLocalPermN6
end
end Q484.MixedSlots


