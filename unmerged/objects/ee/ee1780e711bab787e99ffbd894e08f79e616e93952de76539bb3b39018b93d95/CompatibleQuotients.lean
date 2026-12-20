import Q484.Height.PullbackSection
namespace Q484.Height

variable {H S T : Type} [AddCommGroup H] [AddCommGroup S] [AddCommGroup T]

theorem compatible_quotients (d : H →+ S) (θ : H →+ T)
    (hd : Function.Surjective d) (ht : Function.Surjective θ)
    (same : ∀ x, d x = 0 ↔ θ x = 0) :
    ∃ φ : S ≃+ T, ∀ x, φ (d x) = θ x := by
  have eq (x y : H) : d x = d y ↔ θ x = θ y := by
    simpa only [map_sub,sub_eq_zero] using same (x-y)
  have hd₀ := hd
  choose inv he using hd₀
  let f : S →+ T := AddMonoidHom.mk' (fun s => θ (inv s)) (by
    intro x y
    rw [← map_add]
    exact (eq _ _).mp (by rw [he,map_add,he,he]))
  have hf (x : H) : f (d x) = θ x := (eq _ _).mp (he _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨u,rfl⟩ := hd x
      obtain ⟨v,rfl⟩ := hd y
      rw [hf,hf] at h
      exact (eq _ _).mpr h
    · intro y
      obtain ⟨x,rfl⟩ := ht y
      exact ⟨d x,hf x⟩
  exact ⟨AddEquiv.ofBijective f bij,hf⟩

end Q484.Height

