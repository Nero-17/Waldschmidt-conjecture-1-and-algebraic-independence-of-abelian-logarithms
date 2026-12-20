import Q484.HeightComplex.MarkedPhysicalGalois
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} {J : I → Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [DistribMulAction (F ≃ₐ[K] F) E]
    [DistribMulAction (F ≃ₐ[K] F) A₀] [DistribMulAction (F ≃ₐ[K] F) A₁] {N : ℕ} [NeZero N]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Lab" => Labels J

def doubleGridReplace {T : Type} (f : Idx → T) (g : Fin 2 → T) : Idx → T
  | .inr (false,j) => g j
  | .inr (true,j) => f (.inr (true,j))
  | .inl i => f (.inl i)

def doubleGridJoin (a : Values (F:=F) Lab) (b : Values (F:=F) (fun _ : Fin 2 => Empty)) :
    Values (F:=F) Lab :=
  ⟨a.X,doubleGridReplace a.B b.B,doubleGridReplace a.W b.W,doubleGridReplace a.W' b.W',a.U,a.Y⟩

lemma doubleGridJoin_transport (g : F ≃ₐ[K] F)
    (a : Values (F:=F) Lab) (b : Values (F:=F) (fun _ : Fin 2 => Empty)) :
    MarkedProjection.transport g (doubleGridJoin a b) =
      doubleGridJoin (MarkedProjection.transport g a) (MarkedProjection.transport g b) := by
  have he (f : Idx → F) (h : Fin 2 → F) :
      (fun i => g (doubleGridReplace f h i)) =
        doubleGridReplace (fun i => g (f i)) (fun i => g (h i)) := by
    funext i
    rcases i with i | ⟨_|_,j⟩ <;> rfl
  simp only [MarkedProjection.transport,doubleGridJoin,he]

variable (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

def manyNodeDoubleGood (_r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) : Prop :=
  Good (base z) mark ∧ (∀ j, a j ≠ 0) ∧ (∀ j, b j ≠ 0)

def manyNodeDoublePhysical (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) :
    Values (F:=F) Lab :=
  doubleGridJoin (J:=J)
    (gridPhysical (J:=Labels J) (L:=F) W₁ (ZMod.val r) N (fun i => φ₁ (combined (base z) (fun _ => b) i))
      (fun i j => φ₁ (marks mark i j)) (vec r z a b) (tor r z a b))
    (gridPhysical (J:=fun _ : Fin 2 => Empty) (L:=F) W₀ (ZMod.val r) N (fun i => φ₀ (a i))
      (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j))

variable (g : F ≃ₐ[K] F)
    (hq : ∀ z i, g • base z i = base (g • z) i)
    (hd : ∀ i j, g • mark i j = mark i j)
include hq hd in
theorem manyNodeDoubleGood_act (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) :
    manyNodeDoubleGood base mark r z a b ↔
      manyNodeDoubleGood base mark r (g • z) (fun j => g • a j) (fun j => g • b j) := by
  have hzero {T : Type} [AddCommGroup T] [DistribMulAction (F ≃ₐ[K] F) T] (x : T) :
      g • x ≠ 0 ↔ x ≠ 0 := by
    let e := DistribMulAction.toAddEquiv T g
    change e x ≠ 0 ↔ _
    rw [← map_zero e,e.injective.ne_iff,map_zero]
  simp only [manyNodeDoubleGood,hzero,good_map (base z) (base (g • z)) mark
    (DistribMulAction.toAddEquiv A₁ g) (hq z) hd]

include hq hd in
theorem manyNodeDoublePhysical_act
    (he₀ : ∀ y, φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ y, φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (hb : ∀ r z a b, manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i)
    (hc : ∀ r z a b, manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) (h : manyNodeDoubleGood base mark r z a b) :
    MarkedProjection.transport g (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b) =
      manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r (g • z) (fun j => g • a j)
        (fun j => g • b j) := by
  unfold manyNodeDoublePhysical
  rw [doubleGridJoin_transport]
  apply congrArg₂ doubleGridJoin
  · refine gridPhysical_transport W₁ g _ _ _ _ _ _ _ _ _ ?_ ?_ (hb r z a b h) (hc r z a b h)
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
  · exact gridPhysical_transport W₀ g _ _ _ _ _ _ _ _ _ (fun i => he₀ (a i))
      (fun _ j => Empty.elim j) (fun i => hb r z a b h (.inr (false,i))) (fun _ j => Empty.elim j)
#print axioms manyNodeDoublePhysical
#print axioms manyNodeDoubleGood_act
#print axioms manyNodeDoublePhysical_act
end
end Q484.JointCrystal
