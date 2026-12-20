import Q484.HeightFull.MarkedUnitSection

namespace Q484.Height.MarkedUnit
variable {T H T' H' K F : Type} [AddCommGroup T] [AddCommGroup H]
  [AddCommGroup T'] [AddCommGroup H'] [Field K] [Field F]

theorem markedCoordinate_baseChange
    (p : T →+ H) (κ : p.ker ≃+ Additive Kˣ) (s : H → T) (hs : ∀ x, p (s x) = x)
    (p' : T' →+ H') (κ' : p'.ker ≃+ Additive Fˣ) (s' : H' → T') (hs' : ∀ x, p' (s' x) = x)
    (f : K →+* F) (j : H →+ H') (t : T →+ T')
    (hκ : ∀ u : Kˣ, t (κ.symm (Additive.ofMul u)).val =
      (κ'.symm (Additive.ofMul (Units.map f.toMonoidHom u))).val)
    (x : T) (hp : j (p x) = p' (t x)) (hsec : t (s (p x)) = s' (j (p x))) :
    markedCoordinate p' κ' s' hs' (t x) =
      Units.map f.toMonoidHom (markedCoordinate p κ s hs x) := by
  let z : p.ker := ⟨x - s (p x), by change p _ = 0; rw [map_sub,hs,sub_self]⟩
  let w : p'.ker := ⟨t x - s' (p' (t x)), by change p' _ = 0; rw [map_sub,hs',sub_self]⟩
  have e : w = κ'.symm (Additive.ofMul (Units.map f.toMonoidHom (κ z).toMul)) := by
    apply Subtype.ext
    rw [← hκ]
    change t x - s' (p' (t x)) = t (κ.symm (κ z)).val
    rw [κ.symm_apply_apply]
    change t x - s' (p' (t x)) = t (x - s (p x))
    rw [map_sub,hsec,hp]
  change (κ' w).toMul = Units.map f.toMonoidHom (κ z).toMul
  rw [e,κ'.apply_symm_apply]
  rfl

#print axioms markedCoordinate_baseChange
end Q484.Height.MarkedUnit
