import Q484.Crystal.ExceptionNeroOrderedJoint
import Q484.Crystal.ExceptionNeroOrderedGrid
namespace Q484.Crystal
noncomputable section
variable {I R : Type} {N : ℕ} (port : R → Fin N → I)
    (φ : R → ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)

def neroAllRead (p : R × ((Fin N → Fin 2) → ℂ)) (g : I → NeroSL ℂ) :=
  φ p.1 (neroGridAction (port p.1) g p.2)

theorem exceptionNeroAllRead [Fintype R] :
    LinearMap.range (neroOrderedRead port φ) =
      Submodule.span ℂ (Set.range (neroAllRead port φ)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have eq : neroOrderedRead port φ x = ∑ a, neroAllRead port φ (a,x a) := by
      funext g
      rw [Finset.sum_apply]
      rfl
    rw [eq]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨(a,x a),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,x⟩,rfl⟩
    refine ⟨fun b => if b = a then x else 0, ?_⟩
    funext g
    change (∑ b, φ b (neroGridAction (port b) g (if b = a then x else 0))) = _
    rw [Finset.sum_eq_single a, if_pos rfl]
    · rfl
    · intro b _ h
      rw [if_neg h, map_zero, map_zero]
    · simp

theorem exceptionNeroSpanLift {X Y B C : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (T : X →ₗ[ℂ] Y) (F : B → X) (G : C → X)
    (le : ∀ c, G c ∈ Set.range F)
    (inj : ∀ x ∈ Submodule.span ℂ (Set.range F), T x = 0 → x = 0)
    (grid : Submodule.span ℂ (Set.range (T ∘ G)) =
      Submodule.span ℂ (Set.range (T ∘ F))) :
    Submodule.span ℂ (Set.range G) = Submodule.span ℂ (Set.range F) := by
  have sub : Submodule.span ℂ (Set.range G) ≤ Submodule.span ℂ (Set.range F) :=
    Submodule.span_mono (by rintro _ ⟨c,rfl⟩; exact le c)
  rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span] at grid
  refine le_antisymm sub ?_
  intro x hx
  have h : T x ∈ (Submodule.span ℂ (Set.range G)).map T := by
    rw [grid]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := h
  have z := inj (y-x) (Submodule.sub_mem _ (sub hy) hx) (by rw [map_sub,eq,sub_self])
  rwa [← sub_eq_zero.mp z]

#print axioms exceptionNeroAllRead
#print axioms exceptionNeroSpanLift
end
end Q484.Crystal
