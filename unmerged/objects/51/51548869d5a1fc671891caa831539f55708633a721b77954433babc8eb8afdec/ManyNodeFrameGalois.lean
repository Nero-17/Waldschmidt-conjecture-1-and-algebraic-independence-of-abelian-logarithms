import Q484.JointCrystal.ManyNodeFrameExact
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 1700000
variable {I K F G : Type} {J₀ : I → Type} [Field K] [Field F] [Algebra K F] {d : ℕ}

theorem manyNodeFrameGalois (τ : F →+* ℂ) (g : F ≃ₐ[K] F)
    (ok : G → Prop) (v : G → Values (F := F) J₀) (perm : Equiv.Perm G)
    (Z : FrameForms J₀ d) (E : EllipticChart J₀) (grid : G → Fin d → ℝ)
    (hproj : ∀ x t, ∃ c : Fˣ, ∀ j, g (point (ok x) (v x) t j) =
        (c:F) * point (ok (perm x)) (v (perm x)) t j)
    (hval : ∀ x, ok x → GridValues τ (v x) Z E (fun j => (grid x j : ℂ))) :
    ∀ x, ok x → GridValues (τ.comp g.toRingEquiv.toRingHom) (v x) Z E
      (fun j => (grid (perm x) j : ℂ)) := by
  intro x hx
  let pt := fun y => point (ok y) (v y)
  have hn : ∀ t, pt x t (denom J₀ t) ≠ 0 := (valid _ _).mpr hx
  have hn' : ∀ t, pt (perm x) t (denom J₀ t) ≠ 0 := by
    intro t he
    obtain ⟨c,hc⟩ := hproj x t
    have h := hc (denom J₀ t)
    change pt (perm x) t (denom J₀ t) = 0 at he
    change g (pt x t (denom J₀ t)) = (c:F) * pt (perm x) t (denom J₀ t) at h
    rw [he,mul_zero] at h
    exact hn t (g.injective (h.trans (map_zero g).symm))
  have hr (j : Unit × P J₀) : g (ratio (pt x) j) = ratio (pt (perm x)) j := by
    obtain ⟨c,hc⟩ := hproj x j.1
    unfold ratio pt
    rw [map_div₀,hc,hc,mul_div_mul_left _ _ c.ne_zero]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := generators (v x) hn
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆,_⟩ := generators (v (perm x)) hn'
  have h := hval (perm x) ((valid _ _).mp hn')
  have hw (i : I) : g ((v x).W i) = (v (perm x)).W i :=
    (congrArg g (h₃ i).symm).trans ((hr _).trans (k₃ i))
  refine ⟨?_,?_,?_,?_,?_,?_,h.regular,h.plus,h.separated⟩
  · exact (congrArg τ ((congrArg g h₁.symm).trans ((hr _).trans k₁))).trans h.scalar
  · intro i
    exact (congrArg τ ((congrArg g (h₂ i).symm).trans ((hr _).trans (k₂ i)))).trans (h.second i)
  · intro i
    exact (congrArg τ (hw i)).trans (h.wp i)
  · intro i
    exact (congrArg τ ((congrArg g (h₄ i).symm).trans ((hr _).trans (k₄ i)))).trans (h.wp' i)
  · intro i j
    have hu := (congrArg g (h₅ i j).symm).trans ((hr _).trans (k₅ i j))
    rw [map_inv₀,map_sub,hw,inv_inj,sub_right_inj] at hu
    exact (congrArg τ hu).trans (h.mark i j)
  · intro i j
    exact (congrArg τ ((congrArg g (h₆ i j).symm).trans ((hr _).trans (k₆ i j)))).trans (h.torus i j)

#print axioms manyNodeFrameGalois
end Q484.JointCrystal
