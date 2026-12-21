import JQAppSymm

namespace Q484.N13Relabel

variable {G : Type*} [AddCommGroup G]

theorem transport_index (S T : AddSubgroup G) (g : G ≃+ G) :
    (S.map g.toAddMonoidHom ⊔ T).index =
      (S ⊔ T.map g.symm.toAddMonoidHom).index := by
  have ret : (T.map g.symm.toAddMonoidHom).map g.toAddMonoidHom = T := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨g.symm x, ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩
  have eq : (S ⊔ T.map g.symm.toAddMonoidHom).map g.toAddMonoidHom =
      S.map g.toAddMonoidHom ⊔ T := by
    rw [AddSubgroup.map_sup, ret]
  rw [← eq]
  exact (S ⊔ T.map g.symm.toAddMonoidHom).index_map_equiv g

theorem stopping_lower [Finite G] (S T : AddSubgroup G) (g : G ≃+ G)
    {w r Λ D : ℕ} (hr : r < w) (hD : D ≤ Λ)
    (hdiv : Λ ^ (w - r) ∣ (S ⊔ T.map g.symm.toAddMonoidHom).index) :
    Λ ^ (w - r) ≤ (S.map g.toAddMonoidHom ⊔ T).index ∧
      D ≤ (S.map g.toAddMonoidHom ⊔ T).index := by
  rw [transport_index S T g]
  have lower := Nat.le_of_dvd AddSubgroup.index_pos hdiv
  refine ⟨lower, hD.trans (le_trans ?_ lower)⟩
  apply Nat.le_self_pow
  omega

end Q484.N13Relabel
