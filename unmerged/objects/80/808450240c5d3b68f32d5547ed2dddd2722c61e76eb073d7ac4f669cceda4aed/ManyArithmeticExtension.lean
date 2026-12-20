import Q484.JointCrystal.ManyArithmeticFrob
namespace Q484.JointCrystal
open Q484.Criterion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [Algebra L ℂ] [FiniteDimensional L F]

theorem many_matrix_extension (imag : L) (himag : imag ^ 2 = -1)
    {I V G : Type} [Fintype I] (s : Finset V)
    (M : (↥s × G × (F →ₐ[L] ℂ)) → I → ℂ) :
    ∃ Y : V → G → (F →ₐ[ℚ] ℂ) → I → ℂ,
      (∀ k : ↥s × G × (F →ₐ[L] ℂ), Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ) = M k) ∧
      (∀ v ∈ s, ∀ i (φ : F →ₐ[L] ℂ) a,
        Y v i (conjEmbedding (φ.restrictScalars ℚ)) a = star (Y v i (φ.restrictScalars ℚ) a)) := by
  classical
  let g : (F →ₐ[L] ℂ) ⊕ (F →ₐ[L] ℂ) → (F →ₐ[ℚ] ℂ) :=
    Sum.elim (fun φ => φ.restrictScalars ℚ) (fun φ => conjEmbedding (φ.restrictScalars ℚ))
  have sep (φ ψ : F →ₐ[L] ℂ) :
      conjEmbedding (φ.restrictScalars ℚ) ≠ ψ.restrictScalars ℚ := by
    intro h
    apply Q484.Local.prolongations_not_conjugate imag himag φ ψ
    exact RingHom.ext fun x => DFunLike.congr_fun h x
  have inj : Function.Injective g := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (AlgHom.ext fun x => DFunLike.congr_fun h x)
      | inr b => exact (sep b a h.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (sep a b h).elim
      | inr b =>
        change conjEmbedding (a.restrictScalars ℚ) = conjEmbedding (b.restrictScalars ℚ) at h
        have he := congrArg conjEmbedding h
        rw [conjEmbedding_twice, conjEmbedding_twice] at he
        exact congrArg Sum.inr (AlgHom.ext fun x => DFunLike.congr_fun he x)
  let f := fun (v : ↥s) (i : G) => Sum.elim (fun φ => M (v,i,φ))
    (fun φ a => star (M (v,i,φ) a))
  let Y := fun v i => if hv : v ∈ s then Function.extend g (f ⟨v,hv⟩ i) (fun _ => 0)
    else (fun _ => 0)
  have good (v : ↥s) (i : G) (a : (F →ₐ[L] ℂ) ⊕ (F →ₐ[L] ℂ)) :
      Y v.val i (g a) = f v i a := by
    simp only [Y,dif_pos v.property]
    exact inj.extend_apply _ _ _
  refine ⟨Y,fun k => good k.1 k.2.1 (.inl k.2.2),?_⟩
  intro v hv i φ a
  exact (congrFun (good ⟨v,hv⟩ i (.inr φ)) a).trans
    (congrArg star (congrFun (good ⟨v,hv⟩ i (.inl φ)) a)).symm
end Q484.JointCrystal
