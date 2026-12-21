import GraphSection

namespace Q484.Curve
variable {B C W : Type*}
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup W] [Module ℚ W]

theorem actualQuotientGraph (π : C →ₗ[ℚ] B) (r : C →ₗ[ℚ] W)
    (hs : Function.Surjective π) (hk : LinearMap.ker π = ⊥) :
    (∀ w, ((0 : B), w) ∈ LinearMap.range (π.prod r) → w = 0) ∧
    ∃ f : B →ₗ[ℚ] W, ∀ b w, (b, w) ∈ LinearMap.range (π.prod r) ↔ w = f b := by
  let E := LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hk, hs⟩
  let D := Submodule.span ℚ ({r.comp E.symm.toLinearMap} : Set (B →ₗ[ℚ] W))
  have right : ∀ b, π (E.symm.toLinearMap b) = (1 : ℚ) • b := by
    intro b
    rw [one_smul]
    exact E.apply_symm_apply b
  have left : ∀ c, E.symm.toLinearMap (π c) = (1 : ℚ) • c := by
    intro c
    rw [one_smul]
    exact E.symm_apply_apply c
  have halg : r.comp E.symm.toLinearMap ∈ D :=
    Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hvert,f,hf⟩ :=
    graph_section_of_inverse D π r E.symm.toLinearMap 1 one_ne_zero right left halg
  refine ⟨hvert,f.val,fun b w => ⟨?_,?_⟩⟩
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd⟩ := hf b
    have hπc : π c = b := congrArg Prod.fst hc
    have hπd : π d = b := congrArg Prod.fst hd
    have hdc : d = c := (LinearMap.ker_eq_bot.mp hk) (hπd.trans hπc.symm)
    subst d
    exact congrArg Prod.snd (hc.symm.trans hd)
  · intro hw
    subst w
    exact hf b

end Q484.Curve
