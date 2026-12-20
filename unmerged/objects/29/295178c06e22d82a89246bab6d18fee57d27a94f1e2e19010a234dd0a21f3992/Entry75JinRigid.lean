import Q484.SingleCrystal.WindowRigidSection
import Q484.SingleCrystal.WindowWeil
namespace Q484.JointCrystal
open Q484.Height
set_option maxHeartbeats 1600000
noncomputable section
variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
  (N : ℕ) (s : H →+ A) (κ : s.ker ≃+ Additive Lˣ)
  (u : A →+ H) (hu : ∀ x, s (u x) = N • x)

def entry75JinSplit : nPullback N s ≃+ (A × Additive Lˣ) where
  toFun x := (x.val.1, κ ⟨x.val.2 - u x.val.1, by
    change s (x.val.2 - u x.val.1) = 0
    rw [map_sub, hu, show N • x.val.1 = s x.val.2 from x.property, sub_self]⟩)
  invFun y := ⟨(y.1,(κ.symm y.2).val + u y.1), by
    change N • y.1 = s ((κ.symm y.2).val + u y.1)
    rw [map_add,hu,show s (κ.symm y.2).val = 0 from (κ.symm y.2).property,zero_add]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp
  right_inv := by
    intro y
    apply Prod.ext
    · rfl
    · dsimp
      apply κ.symm.injective
      rw [κ.symm_apply_apply]
      apply Subtype.ext
      exact add_sub_cancel_right _ _
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · dsimp
      rw [← map_add]
      apply congrArg κ
      apply Subtype.ext
      simp
      <;> abel

theorem entry75JinSplit_pair (g : A → Lˣ)
    (rigid : ∀ a : killedBy N A, (κ ⟨u a.val,by
      change s (u a.val) = 0
      rw [hu]; exact a.property⟩).toMul = g 0 / g a.val)
    (a : killedBy N A) :
    ((entry75JinSplit N s κ u hu (pullbackSection N s a).val).2).toMul = g a.val / g 0 := by
  let v : s.ker := ⟨u a.val,by change s (u a.val) = 0; rw [hu]; exact a.property⟩
  have hv : (entry75JinSplit N s κ u hu (pullbackSection N s a).val).2 = κ (-v) := by
    apply congrArg κ
    exact Subtype.ext (zero_sub (u a.val))
  rw [hv,map_neg]
  change (κ v).toMul⁻¹ = _
  rw [show (κ v).toMul = _ from rigid a, inv_div]

#print axioms entry75JinSplit_pair
section
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
variable {K : Type} [Field K] [Algebra K L] [DecidableEq L]
    {W : WeierstrassCurve.Affine K}

def entry75JinInverse (e : WindowWeil W L) : WindowWeil W L where
  e n hn := -e.e n hn
  alt := by intros; simp [e.alt]
  onto := by
    intro n hn z
    obtain ⟨x,y,h⟩ := e.onto n hn (-z)
    exact ⟨x,y,by simp [h]⟩
  equiv := by intros; simp [e.equiv]
end

section
variable {T Γ : Type} [AddCommGroup T] [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
def entry75JinRigid (P : A) (q : PullIndex N P) (base : ∀ γ : Γ, γ • P = P)
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (H : PullIndex N P → Type) [∀ r, AddCommGroup (H r)]
    (π : ∀ r, H r →+ A) (φ : ∀ r, nPullback N (π r) ≃+ T)
    (respectsBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x)
    (lift : ∀ γ : Γ, H q →+ H (pullIndexTranslate N P base γ q))
    (comm : ∀ (γ : Γ) h, γ • π q h = π (pullIndexTranslate N P base γ q) (lift γ h))
    (twist : Γ → CurveTwistDiagram L T)
    (conjugate : ∀ (γ : Γ) x, (twist γ).Evaluates (γ • φ q x) (φ (pullIndexTranslate N P base γ q)
      (nPullbackMap N (π q) _ (pullBaseMap γ) (lift γ) (comm γ) x)))
    (K : killedBy N A → Type) [∀ t, AddCommGroup (K t)]
    (s : ∀ t, K t →+ A) (κ : ∀ t, (s t).ker ≃+ Additive Lˣ)
    (u : ∀ t, A →+ K t) (hu : ∀ t x, s t (u t x) = N • x)
    (g : killedBy N A → A → Lˣ)
    (rigid : ∀ t (a : killedBy N A), (κ t ⟨u t a.val,by
      change s t (u t a.val) = 0
      rw [hu]; exact a.property⟩).toMul = g t 0 / g t a.val)
    (milne : ∀ t a, (e a t).val.toMul = g t 0 / g t a.val)
    (F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
      baerFibre (π q) (s t) →+ H r)
    (overSum : ∀ r t h z, π r (F r t h z) = π q z.val.1)
    (diagram : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val → CurveBaerDiagram L T)
    (coordinates : ∀ r t h (a : A) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
      (diagram r t h).Evaluates (φ r (baerPoint N (π r) a (F r t h z) (ha.trans (overSum r t h z).symm)))
        (φ q (baerPoint N (π q) a z.val.1 ha))
          (i (κ t ⟨z.val.2 - u t a,by
            change s t (z.val.2 - u t a) = 0
            rw [map_sub,hu,ha,z.property,sub_self]⟩))) :
    WindowRigidSection N P q base i p (-e) where
  H := H
  π := π
  φ := φ
  respectsBase := respectsBase
  lift := lift
  comm := comm
  twist := twist
  conjugate := conjugate
  K := K
  s := s
  ψ := fun t => entry75JinSplit N (s t) (κ t) (u t) (hu t)
  overBase := fun _ _ => rfl
  pair := by
    intro t a
    apply Additive.toMul.injective
    change _ = ((e a t).val.toMul)⁻¹
    rw [milne,inv_div]
    exact entry75JinSplit_pair N (s t) (κ t) (u t) (hu t) (g t) (rigid t) a
  F := F
  overSum := overSum
  diagram := diagram
  coordinates := coordinates

#print axioms entry75JinInverse
#print axioms entry75JinRigid
end
end
end Q484.JointCrystal
