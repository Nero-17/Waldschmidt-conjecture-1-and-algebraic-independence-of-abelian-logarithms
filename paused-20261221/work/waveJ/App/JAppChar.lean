import Mathlib

namespace Q484.JAppEarly

private theorem orthogonality {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (hf : ∀ x y, f (x + y) = f x * f y)
    (a : G) (ha : f a ≠ 1) : ∑ x, f x = 0 := by
  have shift : ∑ x, f (a + x) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addLeft a) f
  simp_rw [hf] at shift
  rw [← Finset.mul_sum] at shift
  exact (mul_eq_zero.mp (show (f a - 1) * ∑ x, f x = 0 by
    rw [sub_mul, one_mul, shift, sub_self])).resolve_left (sub_ne_zero.mpr ha)

private def pairing {N : ℕ} (c x : Fin 3 → Fin 3 → ZMod N) : ZMod N :=
  ∑ i, ∑ j, c i j * x i j

theorem subgroup_alternating_character {N : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) (proper : S ≠ ⊤)
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ S)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ S) :
    ∃ c : Fin 3 → Fin 3 → ZMod N, (∀ i, c i i = 0) ∧
      (∀ i j, c j i = -c i j) ∧ (∃ i j, c i j ≠ 0) ∧
      ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
  classical
  letI := Fintype.ofFinite S
  have basis (c : Fin 3 → Fin 3 → ZMod N) (i j : Fin 3) :
      pairing c (Pi.single i (Pi.single j 1)) = c i j := by
    simp [pairing, Pi.single_apply, ite_apply, mul_ite]
  have right (c x y : Fin 3 → Fin 3 → ZMod N) :
      pairing c (x + y) = pairing c x + pairing c y := by
    simp [pairing, mul_add, Finset.sum_add_distrib]
  have comm (c x : Fin 3 → Fin 3 → ZMod N) : pairing c x = pairing x c := by
    simp [pairing, mul_comm]
  suffices ∃ c : Fin 3 → Fin 3 → ZMod N, c ≠ 0 ∧ ∀ x ∈ S, pairing c x = 0 by
    obtain ⟨c, hn, vanish⟩ := this
    refine ⟨c, fun i => (basis c i i).symm.trans (vanish _ (diagonal i)), ?_, ?_, vanish⟩
    · intro i j
      have h := vanish _ (symmetric j i)
      rw [right, basis, basis] at h
      exact eq_neg_of_add_eq_zero_left h
    · by_contra! h
      exact hn (funext fun i => funext fun j => h i j)
  by_contra! h
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have faithful (z : ZMod N) (hz : z ≠ 0) : χ z ≠ 1 := by
    intro he
    apply hz
    apply ZMod.injective_stdAddChar
    simpa [χ] using he
  let F := fun (c : Fin 3 → Fin 3 → ZMod N) (x : S) => χ (pairing c x.val)
  have row (c : Fin 3 → Fin 3 → ZMod N) (hc : c ≠ 0) : ∑ x : S, F c x = 0 := by
    obtain ⟨x, hx, hx'⟩ := h c hc
    apply orthogonality (F c) _ ⟨x, hx⟩ (faithful _ hx')
    intro u v
    change χ (pairing c (u.val + v.val)) = _
    rw [right, AddChar.map_add_eq_mul]
  have col (x : S) (hx : x ≠ 0) : ∑ c, F c x = 0 := by
    have ex : ∃ i j, x.val i j ≠ 0 := by
      by_contra! bad
      exact hx (Subtype.ext (funext fun i => funext fun j => bad i j))
    obtain ⟨i, j, hij⟩ := ex
    refine orthogonality (fun c => F c x) ?_ (Pi.single i (Pi.single j 1)) ?_
    · intro a b
      change χ (pairing (a + b) x.val) = _
      rw [comm, right, AddChar.map_add_eq_mul, comm x.val a, comm x.val b]
    · change χ (pairing (Pi.single i (Pi.single j 1)) x.val) ≠ 1
      rw [comm, basis]
      exact faithful _ hij
  have eq : (∑ c, ∑ x : S, F c x) = ∑ x : S, ∑ c, F c x := Finset.sum_comm
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun c _ hc => row c hc),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun x _ hx => col x hx)] at eq
  have sizes : Fintype.card S = Fintype.card (Fin 3 → Fin 3 → ZMod N) := by
    simp [F, pairing] at eq
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast eq
  have onto := (Fintype.bijective_iff_injective_and_card
    (fun x : S => x.val)).mpr ⟨Subtype.val_injective, sizes⟩
  apply proper
  exact top_unique fun x _ => by
    obtain ⟨y, rfl⟩ := onto.2 x
    exact y.property

end Q484.JAppEarly
