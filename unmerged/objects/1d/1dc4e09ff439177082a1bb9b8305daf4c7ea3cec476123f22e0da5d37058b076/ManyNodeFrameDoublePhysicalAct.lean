import Q484.JointCrystal.ManyNodeFrameDoublePhysical
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2200000
variable {I E A₀ A₁ F K : Type} {J : I → Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [DistribMulAction (F ≃ₐ[K] F) E]
    [DistribMulAction (F ≃ₐ[K] F) A₀] [DistribMulAction (F ≃ₐ[K] F) A₁] {N : ℕ} [NeZero N]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Lab" => Labels J


set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)


variable (g : F ≃ₐ[K] F)
    (hq : ∀ z i, g • base z i = base (g • z) i)
    (hd : ∀ i j, g • mark i j = mark i j)

include hq hd in
theorem manyNodeDoublePhysical_act
    (he₀ : ∀ y : A₀, φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ y : A₁, φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (hb : ∀ (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i)
    (hc : ∀ (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) (h : manyNodeDoubleGood base mark r z a b) :
    MarkedProjection.transport g (manyNodeDoublePhysical (K:=K) (F:=F) (J:=J) (N:=N) W₀ W₁ base mark φ₀ φ₁ vec tor r z a b) =
      manyNodeDoublePhysical (K:=K) (F:=F) (J:=J) (N:=N) W₀ W₁ base mark φ₀ φ₁ vec tor r (g • z) (fun j => g • a j)
        (fun j => g • b j) := by
  unfold manyNodeDoublePhysical
  rw [doubleGridJoin_transport]
  apply congrArg₂ (doubleGridJoin (J:=J) (F:=F))
  · refine gridPhysical_transport (J:=Labels J) W₁ g _ _ _ _ _ _ _ _ _ ?_ ?_ (hb r z a b h) (hc r z a b h)
    · intro i
      rw [← he₁]
      cases i with
      | inl i => exact congrArg φ₁ (hq z i).symm
      | inr i => rfl
    · intro i j
      rw [← he₁]
      cases i with
      | inl i => exact congrArg φ₁ (hd i j)
      | inr i => exact Empty.elim j
  · exact gridPhysical_transport (J:=fun _ : Fin 2 => Empty) W₀ g _ _ _ _ _ _ _ _ _ (fun i => he₀ (a i))
      (fun _ j => Empty.elim j) (fun i => hb r z a b h (.inr (false,i))) (fun _ j => Empty.elim j)

#print axioms manyNodeDoublePhysical_act
end
end Q484.JointCrystal
