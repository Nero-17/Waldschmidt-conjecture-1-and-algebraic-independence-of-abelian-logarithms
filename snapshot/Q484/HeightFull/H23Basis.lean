import Q484.HeightFull.ChosenTowerConjugates

namespace Q484.HeightFull
open Q484.Height

theorem h23Basis {N : ℕ} {B A : Type} [AddCommGroup B] [AddCommGroup A]
    (basis : killedBy N B ≃+ ZMod N × ZMod N) (ι : B →+ A) (g : B ≃+ B)
    {F : Type} (coord : B → Fin 3 → F) (τ σ : F → ℂ)
    (compat : ∀ v r, σ (coord v r) = τ (coord (g v) r))
    (period : ℤ × ℤ → A) (expE : ℂ × ℂ → A)
    (S : ℂ → ℂ) (value : ℂ → ℂ → Fin 3 → ℂ)
    (hp : ∀ v : ℤ × ℤ, ι (basis.symm (v.1, v.2)).val = period v)
    (hc : ∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      S z ≠ 0 ∧ ∀ r, τ (coord v r) = value z t r) :
    ∃ (basis' : killedBy N B ≃+ ZMod N × ZMod N) (ι' : B →+ A),
      (∀ v : ℤ × ℤ, ι' (basis'.symm (v.1, v.2)).val = period v) ∧
      (∀ v z t, v ≠ 0 → expE (z,t) = ι' v →
        S z ≠ 0 ∧ ∀ r, σ (coord v r) = value z t r) := by
  have stable (f : B ≃+ B) (x : killedBy N B) : N • f x.val = 0 := by
    have hx : N • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]
  let e : killedBy N B ≃+ killedBy N B :=
    { toFun := fun x => ⟨g x.val, stable g x⟩
      invFun := fun x => ⟨g.symm x.val, stable g.symm x⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
  refine ⟨e.trans basis, ι.comp g.toAddMonoidHom, ?_, ?_⟩
  · intro v
    change ι (g (g.symm (basis.symm (v.1, v.2)).val)) = period v
    rw [g.apply_symm_apply, hp v]
  · intro v z t hv h
    have hg : g v ≠ 0 := fun he => hv (g.injective (he.trans (map_zero g).symm))
    obtain ⟨hs, hr⟩ := hc (g v) z t hg h
    exact ⟨hs, fun r => (compat v r).trans (hr r)⟩

#print axioms h23Basis
end Q484.HeightFull
