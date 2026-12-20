import Q484.Crystal.ExceptionNeroGateTable
namespace Q484.Crystal
variable {L X H : Type} [Field L]

theorem exceptionNeroGateRestrict (A : Submodule L (X → L)) (G : H → X) (f : H → L)
    (hf : f ∈ Submodule.span L (Set.range fun a : ↥A => fun h => a.val (G h))) :
    ∃ x ∈ A, ∀ h, f h = x (G h) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    exact ⟨x.val,x.property,fun _ => rfl⟩
  | zero => exact ⟨0,A.zero_mem,fun _ => rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,hx,ex⟩ := hu
    obtain ⟨y,hy,ey⟩ := hv
    exact ⟨x+y,A.add_mem hx hy,fun h => by rw [Pi.add_apply,ex,ey]; rfl⟩
  | smul c u _ hu =>
    obtain ⟨x,hx,ex⟩ := hu
    exact ⟨c • x,A.smul_mem c hx,fun h => by rw [Pi.smul_apply,ex]; rfl⟩

theorem exceptionNeroGateAugment [Fintype H] (A : Submodule L (X → L)) (G : H → X)
    (sep : ∀ f ∈ A, (∀ h, f (G h) = 0) → f = 0) (f : X → L)
    (localize : ∀ (D : Type) [Fintype D] (P : D → X),
      ∃ u ∈ A, ∀ h, f (P h) = u (P h)) : f ∈ A := by
  obtain ⟨u,hu,eu⟩ := localize H G
  suffices f = u by rwa [this]
  funext x
  let P : Option H → X := fun i => Option.elim i x G
  obtain ⟨v,hv,ev⟩ := localize (Option H) P
  have eq : v - u = 0 := by
    apply sep _ (A.sub_mem hv hu)
    intro h
    exact sub_eq_zero.mpr ((ev (some h)).symm.trans (eu h))
  exact (ev none).trans (congrFun (sub_eq_zero.mp eq) x)

theorem exceptionNeroGateReflect (A B : Submodule L (X → L)) (G : H → X)
    (sep : ∀ f ∈ A, (∀ h, f (G h) = 0) → f = 0) (inc : B ≤ A)
    (f : X → L) (hf : f ∈ A)
    (mem : (fun h => f (G h)) ∈ Submodule.span L (Set.range fun a : ↥B => fun h => a.val (G h))) :
    f ∈ B := by
  obtain ⟨u,hu,eu⟩ := exceptionNeroGateRestrict B G _ mem
  have eq := sep (f-u) (A.sub_mem hf (inc hu)) (fun h => sub_eq_zero.mpr (eu h))
  exact (sub_eq_zero.mp eq).symm ▸ hu
#print axioms exceptionNeroGateAugment
#print axioms exceptionNeroGateReflect
end Q484.Crystal
