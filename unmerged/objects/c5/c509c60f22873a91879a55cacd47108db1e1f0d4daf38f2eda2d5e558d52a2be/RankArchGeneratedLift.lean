import Q484.Height.VectorTorsion
namespace Q484.Height
variable {G B E : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]

theorem rankArchGeneratedLift (N : ℕ) (π : G →+ B) (Q R : G) (hQ : N • Q = R)
    (free : ∀ k : ℤ, k • π R = 0 → k = 0)
    (p : E →+ B) (V : E) (hv : p V = π Q)
    (β : killedBy N B →+ E) (hb : ∀ a, p (β a) = a.val) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ h : U →+ E, (∀ x, p (h x) = π x.val) ∧
      (∀ x : U, x.val = R → h x = N • V) ∧
      (∀ (x : U) (a : killedBy N G), x.val = a.val → h x = β (torsionProjection N π a)) ∧
      (∀ (x : U) (k : ℤ) (a : killedBy N G), x.val = k • Q + a.val →
        h x = k • V + β (torsionProjection N π a)) := by
  intro U
  let g : (ℤ × killedBy N G) →+ U :=
    { toFun := fun z => ⟨z.1 • Q + z.2.val, AddSubgroup.mem_sup.mpr
        ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨z.1,rfl⟩,_,z.2.property,rfl⟩⟩
      map_zero' := by
        apply Subtype.ext
        change (0:ℤ) • Q + (0:G) = 0
        simp
      map_add' := by
        intro z w
        apply Subtype.ext
        change (z.1+w.1) • Q + (z.2.val+w.2.val) =
          (z.1 • Q + z.2.val) + (w.1 • Q + w.2.val)
        rw [add_smul,add_add_add_comm] }
  have bij : Function.Bijective g := by
    constructor
    · refine (injective_iff_map_eq_zero g).mpr ?_
      rintro ⟨k,a⟩ h
      have he : k • Q + a.val = 0 := congrArg Subtype.val h
      have hk : k = 0 := by
        apply free
        rw [← hQ,← map_zsmul,← smul_comm N k Q]
        have hn := congrArg (fun x : G => N • x) he
        simp only [smul_add,show N • a.val = 0 from a.property,add_zero,smul_zero] at hn
        rw [hn,map_zero]
      subst k
      rw [zero_smul,zero_add] at he
      exact Prod.ext rfl (Subtype.ext he)
    · intro x
      obtain ⟨u,hu,a,ha,e⟩ := AddSubgroup.mem_sup.mp x.property
      obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
      exact ⟨(k,⟨a,ha⟩),Subtype.ext e⟩
  let equiv := AddEquiv.ofBijective g bij
  let f : (ℤ × killedBy N G) →+ E :=
    { toFun := fun z => z.1 • V + β (torsionProjection N π z.2)
      map_zero' := by simp
      map_add' := by intro z w; simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add,add_add_add_comm] }
  let h := f.comp equiv.symm.toAddMonoidHom
  have form (x : U) (k : ℤ) (a : killedBy N G) (hx : x.val = k • Q + a.val) :
      h x = k • V + β (torsionProjection N π a) := by
    have he : x = equiv (k,a) := Subtype.ext hx
    rw [he]
    exact congrArg f (equiv.symm_apply_apply (k,a))
  refine ⟨h,?_,?_,?_,form⟩
  · intro x
    obtain ⟨⟨k,a⟩,rfl⟩ := bij.2 x
    rw [form _ k a rfl,map_add,map_zsmul,hv,hb]
    exact (map_add π (k • Q) a.val |>.trans (by rw [map_zsmul]; rfl)).symm
  · intro x hx
    rw [form x (N:ℤ) 0 (by simp [hx,hQ])]
    simp
  · intro x a hx
    rw [form x 0 a (by simp [hx])]
    simp
#print axioms rankArchGeneratedLift
end Q484.Height
