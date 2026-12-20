import Q484.Tensor.Separation

namespace Q484.Tensor
variable {N : ℕ}
def sepLabel (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (a : Matrix (Fin 3) (Fin 3) ℕ) (x : S) : ZMod N :=
  ∑ i : Fin 3 × Fin 3, (a i.1 i.2 : ZMod N) * x.val i

def sepConditioned (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (h : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ a b : Matrix (Fin 3) (Fin 3) ℕ, (∀ i j, a i j < N) →
    (∀ i j, b i j < N) → sepLabel S a = sepLabel S b →
    (∑ i, ∑ j, (a i j : ℂ) * h i j) =
    (∑ i, ∑ j, (b i j : ℂ) * h i j) → a = b

theorem sep_no_skew (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (h : Matrix (Fin 3) (Fin 3) ℂ) (hs : h.transpose = h) (hc : sepConditioned S h)
    (c : Fin 3 × Fin 3 → ZMod N) (hz : ∀ x ∈ S, ∑ i, c i * x i = 0)
    (a : Matrix (Fin 3) (Fin 3) ℕ) (ha : ∀ i j, a i j < N)
    (he : ∀ i j, (a i j : ZMod N) - a j i = c (i,j)) : c = 0 := by
  have hl : sepLabel S a = sepLabel S a.transpose := by
    funext x
    apply sub_eq_zero.mp
    unfold sepLabel
    rw [← Finset.sum_sub_distrib]
    simp only [Matrix.transpose_apply, ← sub_mul, he, Prod.mk.eta]
    exact hz x.val x.property
  have hsym := separation_skew_collision N (sepLabel S) h hs hc a ha hl
  ext ⟨i,j⟩
  have heq : a i j = a j i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℕ => M i j) hsym
  rw [← he, heq, sub_self]
  rfl

theorem sep_comap_proper {G : Type} [AddCommGroup G] (S T : AddSubgroup G)
    (g : G ≃+ G) (h : 1 < (S.map g.toAddMonoidHom ⊔ T).index) :
    S ⊔ T.comap g.toAddMonoidHom ≠ ⊤ := by
  intro he
  have ht : S.map g.toAddMonoidHom ⊔ T = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := g.surjective x
    have hy : y ∈ S ⊔ T.comap g.toAddMonoidHom := by rw [he]; trivial
    obtain ⟨s,hs,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp hy
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨g s,⟨s,hs,rfl⟩,g t,ht,rfl⟩
  exact (ne_of_gt h) (AddSubgroup.index_eq_one.mpr ht)
#print axioms sep_no_skew
#print axioms sep_comap_proper
end Q484.Tensor
