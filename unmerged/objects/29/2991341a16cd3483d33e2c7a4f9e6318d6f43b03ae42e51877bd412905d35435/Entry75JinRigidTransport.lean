import Q484.SingleCrystal.WindowRigidSection
namespace Q484.JointCrystal
open Q484.Height
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {A B T L Γ U V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
  [AddCommGroup U] [AddCommGroup V] [Field L] [Group Γ] [DistribMulAction Γ A]
  [DistribMulAction Γ B] [DistribMulAction Γ T] (N : ℕ) (b : A ≃+ B)

def jinRigidPull (p : U →+ A) :
    nPullback N (b.toAddMonoidHom.comp p) ≃+ nPullback N p where
  toFun := nPullbackMap N _ _ b.symm.toAddMonoidHom (AddMonoidHom.id U)
    (fun u => b.symm_apply_apply (p u))
  invFun := nPullbackMap N _ _ b.toAddMonoidHom (AddMonoidHom.id U) (fun _ => rfl)
  left_inv _ := Subtype.ext (Prod.ext (b.apply_symm_apply _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (b.symm_apply_apply _) rfl)
  map_add' x y := Subtype.ext (Prod.ext (map_add b.symm _ _) rfl)

def jinRigidBaer (p : U →+ A) (s : V →+ A) :
    baerFibre (b.toAddMonoidHom.comp p) (b.toAddMonoidHom.comp s) →+ baerFibre p s where
  toFun z := ⟨z.val,b.injective z.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def jinRigidIndex (P : B) (q : PullIndex N P) : PullIndex N (b.symm P) :=
  ⟨b.symm q.val,by rw [← map_nsmul,q.property]⟩

def jinRigidPair (e : killedBy N B →+ (killedBy N B →+ killedBy N (Additive Lˣ))) :
    killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)) where
  toFun a := (e (torsionProjection N b.toAddMonoidHom a)).comp (torsionProjection N b.toAddMonoidHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable (hb : ∀ (g : Γ) x, b (g • x) = g • b x) (P : B) (q : PullIndex N P)
  (base : ∀ g : Γ, g • P = P) (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N B →+ (killedBy N B →+ killedBy N (Additive Lˣ)))

include hb in
theorem jinRigidSymm (g : Γ) (x : B) : b.symm (g • x) = g • b.symm x := by
  apply b.injective
  rw [hb,b.apply_symm_apply,b.apply_symm_apply]

include hb in
theorem jinRigidFixed (base : ∀ g : Γ, g • P = P) (g : Γ) : g • b.symm P = b.symm P := by
  rw [← jinRigidSymm b hb,base]

def entry75JinRigidTransport
    (C : WindowRigidSection N (b.symm P) (jinRigidIndex N b P q)
      (jinRigidFixed b hb P base) i p (jinRigidPair N b e)) :
    WindowRigidSection N P q base i (b.toAddMonoidHom.comp p) e := by
  let r := jinRigidIndex N b P
  let t := torsionProjection N b.symm.toAddMonoidHom
  let π := fun z => b.toAddMonoidHom.comp (C.π (r z))
  let s := fun a => b.toAddMonoidHom.comp (C.s (t a))
  let φ := fun z => (jinRigidPull N b (C.π (r z))).trans (C.φ (r z))
  have aux (g : Γ) (u : PullIndex N (b.symm P))
      (hu : u = pullIndexTranslate N (b.symm P) (jinRigidFixed b hb P base) g (r q)) :
      ∃ (l : C.H (r q) →+ C.H u)
        (h : ∀ x, g • C.π (r q) x = C.π u (l x)), ∀ x,
        (C.twist g).Evaluates (g • C.φ (r q) x)
          (C.φ u (nPullbackMap N _ _ (pullBaseMap g) l h x)) := by
    subst u
    exact ⟨C.lift g,C.comm g,C.conjugate g⟩
  have aux' (g : Γ) := aux g (r (pullIndexTranslate N P base g q))
    (Subtype.ext (jinRigidSymm b hb g q.val))
  choose l h hc using aux'
  have comm (g : Γ) (x : C.H (r q)) :
      g • π q x = π (pullIndexTranslate N P base g q) (l g x) := by
    exact (hb g _).symm.trans (congrArg b (h g x))
  have sub (z : PullIndex N P) (a : killedBy N B) (ha : z.val - q.val = a.val) :
      (r z).val - (r q).val = (t a).val := (map_sub b.symm _ _).symm.trans (congrArg b.symm ha)
  refine {
    H := fun z => C.H (r z)
    π := π
    φ := φ
    respectsBase := ?_
    lift := l
    comm := comm
    twist := C.twist
    conjugate := ?_
    K := fun a => C.K (t a)
    s := s
    ψ := fun a => ((jinRigidPull N b (C.s (t a))).trans (C.ψ (t a))).trans
      (b.prodCongr (AddEquiv.refl (Additive Lˣ)))
    overBase := ?_
    pair := ?_
    F := fun z a ha => (C.F _ _ (sub z a ha)).comp (jinRigidBaer b (C.π (r q)) (C.s (t a)))
    overSum := ?_
    diagram := fun z a ha => C.diagram _ _ (sub z a ha)
    coordinates := ?_ }
  · intro z x
    exact (congrArg b (C.respectsBase (r z) (jinRigidPull N b _ x))).trans (b.apply_symm_apply _)
  · intro g x
    have k := hc g (jinRigidPull N b (C.π (r q)) x)
    refine Eq.mp (congrArg ((C.twist g).Evaluates (g • φ q x)) (congrArg (C.φ _) ?_)) k
    exact Subtype.ext (Prod.ext (jinRigidSymm b hb g x.val.1).symm rfl)
  · intro a x
    exact (congrArg b (C.overBase (t a) (jinRigidPull N b _ x))).trans (b.apply_symm_apply _)
  · intro a d
    have ht (u : killedBy N B) : torsionProjection N b.toAddMonoidHom (t u) = u :=
      Subtype.ext (b.apply_symm_apply _)
    have k := C.pair (t a) (t d)
    change _ = (e (torsionProjection N b.toAddMonoidHom (t d))
      (torsionProjection N b.toAddMonoidHom (t a))).val at k
    rw [ht,ht] at k
    exact k
  · intro z a ha v
    exact congrArg b (C.overSum _ _ (sub z a ha) (jinRigidBaer b _ _ v))
  · intro z a ha x v hx
    exact C.coordinates _ _ (sub z a ha) (b.symm x) (jinRigidBaer b _ _ v)
      (by rw [← map_nsmul,hx]; exact b.symm_apply_apply _)
#print axioms entry75JinRigidTransport
end
end Q484.JointCrystal
