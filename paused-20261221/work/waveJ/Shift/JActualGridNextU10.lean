import N13Relabel
namespace Q484.N13Relabel
open Filter

theorem uniform_relabel_supply {G α ι : Type*} [AddCommGroup G] [Finite G] [Finite ι]
    (F : Filter α) (S T : α → AddSubgroup G) (g : ι → G ≃+ G)
    (Λ D : α → ℕ) {w r : ℕ} (supply : α → Prop)
    (hr : r < w) (hΛ : ∀ᶠ W in F, 0 < Λ W)
    (hD : ∀ᶠ W in F, D W ≤ Λ W) (hgrid : ∀ᶠ W in F, supply W)
    (hindex : ∀ i, ∀ᶠ W in F, Λ W ^ w ∣ Λ W ^ r *
      (S W ⊔ (T W).map (g i).symm.toAddMonoidHom).index) :
    ∀ᶠ W in F, supply W ∧ ∀ i,
      Λ W ^ (w - r) ≤ ((S W).map (g i).toAddMonoidHom ⊔ T W).index ∧
      D W ≤ ((S W).map (g i).toAddMonoidHom ⊔ T W).index := by
  have hall : ∀ᶠ W in F, ∀ i, Λ W ^ w ∣ Λ W ^ r *
      (S W ⊔ (T W).map (g i).symm.toAddMonoidHom).index :=
    Filter.eventually_all.mpr hindex
  filter_upwards [hΛ, hD, hgrid, hall] with W hp hd hg hi
  refine ⟨hg, fun i => stopping_lower (S W) (T W) (g i) hr hd ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp r)
  rw [← pow_add, Nat.add_sub_of_le hr.le]
  exact hi i
end Q484.N13Relabel
