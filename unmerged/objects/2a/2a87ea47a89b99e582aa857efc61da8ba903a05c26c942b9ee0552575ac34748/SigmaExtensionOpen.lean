import Q484.HeightFull.SigmaExtensionIso

namespace Q484.Height.SigmaExtension
variable {A L G Γ : Type} [AddCommGroup A] [Field L] [AddCommGroup G]
    [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
    [DistribMulAction Γ G] (E : SigmaExtension A L) (b : A) (inc : Additive Lˣ →+ G)
    (p : G →+ A) (r : G → Additive Lˣ)
    (ker : p.ker = inc.range) (unit : ∀ m, r (inc m) = m)
    (law : ∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b)

include ker unit law in
theorem line_translate (x : G) (m : Additive Lˣ) : r (x + inc m) = r x + m := by
  rw [law, projection_inc inc p ker, E.zero_right, unit, add_zero]

include ker unit law in
theorem line_equivariant [Infinite A] (g : Γ) (hi : ∀ m, g • inc m = inc (g • m))
    (hp : ∀ x, p (g • x) = g • p x)
    (equiv : ∀ a c, E.μ (g • a) (g • c) b = g • E.μ a c b)
    (bad : Set A) (finite : bad.Finite)
    (chart : ∀ a ∉ bad, ∃ z, p z = a ∧ r (g • z) = g • r z) (x : G) :
    r (g • x) = g • r x := by
  have openPoint (y : G) (hy : p y ∉ bad) : r (g • y) = g • r y := by
    obtain ⟨z,hz,hs⟩ := chart (p y) hy
    have h : y-z ∈ p.ker := by
      change p (y-z) = 0
      rw [map_sub,hz,sub_self]
    rw [ker] at h
    obtain ⟨m,hm⟩ := h
    have e : y = z + inc m := by rw [hm,add_sub_cancel]
    rw [e,smul_add,hi,E.line_translate b inc p r ker unit law,
      E.line_translate b inc p r ker unit law,hs,smul_add]
  have hf : (bad ∪ ((fun a => p x + a) ⁻¹' bad)).Finite :=
    finite.union (finite.preimage (add_right_injective (p x)).injOn)
  obtain ⟨a,ha⟩ := hf.exists_notMem
  obtain ⟨y,hy,he⟩ := chart a (fun h => ha (Or.inl h))
  have hxy := openPoint (x+y) (by
    rw [map_add,hy]
    exact fun h => ha (Or.inr h))
  rw [smul_add,law,law,hp,hp,equiv,he,smul_add g (r x + r y),smul_add] at hxy
  exact add_right_cancel (add_right_cancel hxy)

end Q484.Height.SigmaExtension
