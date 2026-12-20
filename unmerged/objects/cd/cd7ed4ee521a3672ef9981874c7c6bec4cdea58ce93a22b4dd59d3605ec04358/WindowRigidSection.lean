import Q484.JointCrystal.CurveRigidGeometry
namespace Q484.JointCrystal
open Q484.Height
noncomputable section

/-- A set-theoretic choice of one point in each fibre gives the
coordinate identities required by CurveRationalFrame. -/
def windowSectionFrame {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
    (N : ℕ) (s : H →+ A) (ψ : nPullback N s ≃+ (A × Additive Lˣ))
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (t : killedBy N A) (hs : Function.Surjective s)
    (pair : ∀ a, (ψ (pullbackSection N s a).val).2 = (e a t).val) :
    CurveRationalFrame N s ψ (fun a => e a (-t)) := by
  let sec := Function.surjInv hs
  have hsec : ∀ z, s (sec z) = z := Function.rightInverse_surjInv hs
  let u : A → nPullback N s := fun z => ⟨(z, sec (N • z)), (hsec _).symm⟩
  let v : H → nPullback N s := fun y =>
    ⟨(0, y - sec (s y)), by
      change N • (0 : A) = s (y - sec (s y))
      rw [smul_zero, map_sub, hsec, sub_self]⟩
  refine ⟨∅, Set.finite_empty, fun z => (ψ (u z)).2.toMul,
    fun y => (ψ (v y)).2.toMul, ?_, ?_⟩
  · intro x _
    have hx : v x.val.2 + u x.val.1 = x := by
      refine Subtype.ext (Prod.ext (zero_add _) ?_)
      change x.val.2 - sec (s x.val.2) + sec (N • x.val.1) = x.val.2
      rw [show N • x.val.1 = s x.val.2 from x.property, sub_add_cancel]
    change _ = ((ψ (v x.val.2)).2 + (ψ (u x.val.1)).2).toMul
    rw [← Prod.snd_add, ← map_add, hx]
  · intro a z _ _
    have hu : u z + (pullbackSection N s a).val = u (z + a.val) := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change sec (N • z) + 0 = sec (N • (z + a.val))
      rw [add_zero, smul_add, show N • a.val = 0 from a.property, add_zero]
    rw [← hu, ← inv_div, ← trivialization_ratio N s ψ a (u z), pair, map_neg]
    rfl
end

variable {A T L Γ : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

structure WindowRigidSection where
  H : PullIndex N P → Type
  [groupH : ∀ r, AddCommGroup (H r)]
  π : ∀ r, H r →+ A
  φ : ∀ r, nPullback N (π r) ≃+ T
  respectsBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x
  lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q)
  comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h)
  twist : Γ → CurveTwistDiagram L T
  conjugate : ∀ (g : Γ) x, (twist g).Evaluates (g • φ q x) (φ (pullIndexTranslate N P base g q)
    (nPullbackMap N (π q) _ (pullBaseMap g) (lift g) (comm g) x))
  K : killedBy N A → Type
  [grp : ∀ t, AddCommGroup (K t)]
  s : ∀ t, K t →+ A
  ψ : ∀ t, nPullback N (s t) ≃+ (A × Additive Lˣ)
  overBase : ∀ t x, (ψ t x).1 = nPullbackPr N (s t) x
  pair : ∀ t a, (ψ t (pullbackSection N (s t) a).val).2 = (e a t).val
  F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
    baerFibre (π q) (s t) →+ H r
  overSum : ∀ r t h z, π r (F r t h z) = π q z.val.1
  diagram : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val → CurveBaerDiagram L T
  coordinates : ∀ r t h (a : A) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
    (diagram r t h).Evaluates (φ r (baerPoint N (π r) a (F r t h z) (ha.trans (overSum r t h z).symm)))
      (φ q (baerPoint N (π q) a z.val.1 ha))
        (i (ψ t (baerPoint N (s t) a z.val.2 (ha.trans z.property))).2)

attribute [instance] WindowRigidSection.groupH WindowRigidSection.grp

variable {N P q base i p e}

noncomputable def WindowRigidSection.geometry (C : WindowRigidSection N P q base i p e)
    (div : Function.Surjective (fun x : A => N • x)) :
    CurveRigidGeometry N P q base i p e where
  H := C.H
  groupH := C.groupH
  π := C.π
  φ := C.φ
  respectsBase := C.respectsBase
  lift := C.lift
  comm := C.comm
  twist := C.twist
  conjugate := C.conjugate
  K := C.K
  grp := C.grp
  s := C.s
  ψ := C.ψ
  overBase := C.overBase
  rational := fun t => windowSectionFrame N (C.s t) (C.ψ t) e t (by
    intro b
    obtain ⟨a,rfl⟩ := div b
    let x := (C.ψ t).symm (a,0)
    have h : x.val.1 = a := by
      change nPullbackPr N (C.s t) x = a
      rw [← C.overBase, show C.ψ t x = (a,0) from (C.ψ t).apply_symm_apply _]
    exact ⟨x.val.2, (show N • x.val.1 = C.s t x.val.2 from x.property).symm.trans
      (congrArg (fun z => N • z) h)⟩) (C.pair t)
  F := C.F
  overSum := C.overSum
  diagram := C.diagram
  coordinates := C.coordinates

#print axioms WindowRigidSection.geometry
end Q484.JointCrystal
