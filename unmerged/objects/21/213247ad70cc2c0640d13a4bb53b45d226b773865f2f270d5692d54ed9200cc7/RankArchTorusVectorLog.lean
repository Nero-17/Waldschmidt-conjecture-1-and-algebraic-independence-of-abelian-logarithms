import Q484.HeightFull.MarkedArchSigma
namespace Q484.Height
open Q484.HeightFull
attribute [local instance] MarkedArchSigmaData.group
variable {G A F V : Type} [AddCommGroup G] [AddCommGroup A] [Field F] [AddCommGroup V]
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}

theorem rankArchTorusVectorLog (d : MarkedArchSigmaData f g₂ x y S lg)
    (π : G →+ A) (β : G → F) (good : G → Prop) (nz : ∀ g, good g → π g ≠ 0)
    (expV : (ℂ × ℂ) →+ V)
    (ker : ∀ v, expV v = 0 → ∃ w, (d.Λ w,d.quasi w) = v)
    (i : ℂ →+ V) (s : A → V) (h : G →+ V)
    (axis : ∀ t, expV (0,t) = i t)
    (sec : ∀ a, a ≠ 0 → expV (lg a,d.ζ (lg a)) = s a)
    (chart : ∀ g, π g ≠ 0 → h g = s (π g) + i (f (β g))) :
    let r := fun a : Subtype good => lg (π a.val)
    let u := fun a : Subtype good => f (β a.val) + d.ζ (r a)
    (∀ a, d.proj (r a) = d.emb (π a.val)) ∧
    (∀ a : Subtype good, f (β a.val) = u a - d.ζ (r a)) ∧
    ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)), ∃ w,
      r ⟨a+c,hac⟩ = r ⟨a,ha⟩ + r ⟨c,hc⟩ + d.Λ w ∧
      u ⟨a+c,hac⟩ = u ⟨a,ha⟩ + u ⟨c,hc⟩ + d.quasi w := by
  intro r u
  refine ⟨fun a => d.law _,fun a => (add_sub_cancel_right (f (β a.val)) (d.ζ (r a))).symm,?_⟩
  have read (a : Subtype good) : expV (r a,u a) = h a.val := by
    have eq : (r a,u a) = (lg (π a.val),d.ζ (lg (π a.val))) + (0,f (β a.val)) := by
      apply Prod.ext
      · exact (add_zero _).symm
      · exact add_comm _ _
    rw [eq,map_add,axis,sec _ (nz _ a.property),chart _ (nz _ a.property)]
  intro a c ha hc hac
  let v := fun x : Subtype good => (r x,u x)
  obtain ⟨w,hw⟩ := ker (v ⟨a+c,hac⟩ - (v ⟨a,ha⟩ + v ⟨c,hc⟩)) (by
    unfold v
    rw [map_sub,map_add expV,read,read,read]
    exact sub_eq_zero.mpr (map_add h a c))
  have e := (sub_eq_iff_eq_add'.mp hw.symm)
  exact ⟨w,congrArg Prod.fst e,congrArg Prod.snd e⟩
#print axioms rankArchTorusVectorLog
end Q484.Height
