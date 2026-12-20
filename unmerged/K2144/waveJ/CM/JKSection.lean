import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

def localTorsion (n : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | n • x = 0}
  zero_mem' := smul_zero n
  add_mem' := by
    intro x y hx hy
    change n • x = 0 at hx
    change n • y = 0 at hy
    change n • (x + y) = 0
    rw [smul_add, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change n • x = 0 at hx
    change n • (-x) = 0
    rw [smul_neg, hx, neg_zero]

variable {K G B : Type*} [AddCommGroup K] [AddCommGroup G] [AddCommGroup B]

noncomputable def localTorsionSectionEquiv (n : ℕ) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val) :
    (localTorsion n K × localTorsion n B) ≃+ localTorsion n G := by
  have killed (b : localTorsion n B) : n • s b = 0 := by
    have hb : n • b = 0 := Subtype.ext b.property
    rw [← map_nsmul, hb, map_zero]
  have vanish (k : K) : π (ι k) = 0 := (exactness _).2 ⟨k, rfl⟩
  let f : (localTorsion n K × localTorsion n B) →+ localTorsion n G :=
    { toFun := fun x => ⟨ι x.1.val + s x.2, by
        change n • (ι x.1.val + s x.2) = 0
        have hk : n • x.1.val = 0 := x.1.property
        rw [smul_add, ← map_nsmul, hk, map_zero, killed, zero_add]⟩
      map_zero' := by
        apply Subtype.ext
        change ι 0 + s 0 = 0
        rw [map_zero, map_zero, zero_add]
      map_add' := by
        intro x y
        apply Subtype.ext
        change ι (x.1.val + y.1.val) + s (x.2 + y.2) =
          (ι x.1.val + s x.2) + (ι y.1.val + s y.2)
        rw [map_add, map_add, add_add_add_comm] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have e : ι x.1.val + s x.2 = ι y.1.val + s y.2 := congrArg Subtype.val h
    have p := congrArg π e
    rw [map_add, map_add, vanish, vanish, zero_add, zero_add, split, split] at p
    have b : x.2 = y.2 := Subtype.ext p
    rw [b] at e
    exact Prod.ext (Subtype.ext (inj (add_right_cancel e))) b
  · intro g
    have hg : n • g.val = 0 := g.property
    let b : localTorsion n B := ⟨π g.val, by
      change n • π g.val = 0
      rw [← map_nsmul, hg, map_zero]⟩
    have h : π (g.val - s b) = 0 := by
      rw [map_sub, split]
      exact sub_self _
    obtain ⟨k, hk⟩ := (exactness _).1 h
    have kt : n • k = 0 := by
      apply inj
      rw [map_nsmul, hk, smul_sub, hg, killed, sub_zero, map_zero]
    refine ⟨(⟨k, kt⟩, b), ?_⟩
    apply Subtype.ext
    change ι k + s b = g.val
    rw [hk, sub_add_cancel]

end Q484.JointCrystal
