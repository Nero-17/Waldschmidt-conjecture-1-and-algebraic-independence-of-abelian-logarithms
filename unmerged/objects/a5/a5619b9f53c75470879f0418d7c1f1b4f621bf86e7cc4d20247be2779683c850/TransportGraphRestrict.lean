import Mathlib

namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
noncomputable section
set_option maxHeartbeats 1600000

def transportOpen (R : Subalgebra k K) (d : K) : Subalgebra k K :=
  R ⊔ Algebra.adjoin k ({d⁻¹} : Set K)

theorem transport_open_mem {R : Subalgebra k K} {d x : K} (hd : d ≠ 0) (h : d*x ∈ R) :
    x ∈ transportOpen R d := by
  have hi : d⁻¹ ∈ transportOpen R d :=
    (show Algebra.adjoin k ({d⁻¹} : Set K) ≤ transportOpen R d from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))
  have hm : d*x ∈ transportOpen R d := (show R ≤ transportOpen R d from le_sup_left) h
  simpa only [inv_mul_cancel_left₀ hd] using (transportOpen R d).mul_mem hi hm

theorem transport_restrict_pair (f : K →ₐ[k] K) (x y : K)
    (R : Subalgebra k K) (d : K) (hd : d ≠ 0) (hx : d*f x ∈ R) (hy : d*f y ∈ R) :
    Algebra.adjoin k ({x,y} : Set K) ≤ (transportOpen R d).comap f := by
  apply Algebra.adjoin_le
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|h
  · exact transport_open_mem hd hx
  obtain rfl := Set.mem_singleton_iff.mp h
  exact transport_open_mem hd hy

theorem transport_restrict_diagram {B C U V : Subalgebra k K} (f : K →ₐ[k] K)
    (hb : B ≤ U.comap f) (hc : C ≤ V.comap f) :
    ∃ (l : B →ₐ[k] U) (r : C →ₐ[k] V)
      (h : ↥(B ⊔ C : Subalgebra k K) →ₐ[k] ↥(U ⊔ V : Subalgebra k K)),
      (∀ x : B, (l x : K) = f (x : K)) ∧ (∀ y : C, (r y : K) = f (y : K)) ∧
      (∀ z : ↥(B ⊔ C : Subalgebra k K), (h z : K) = f (z : K)) ∧
      (∀ x : B, h (Subalgebra.inclusion le_sup_left x) = Subalgebra.inclusion le_sup_left (l x)) ∧
      (∀ y : C, h (Subalgebra.inclusion le_sup_right y) = Subalgebra.inclusion le_sup_right (r y)) := by
  have hs : B ⊔ C ≤ (U ⊔ V).comap f := by
    apply sup_le
    · intro x hx
      exact (show U ≤ U ⊔ V from le_sup_left) (hb hx)
    · intro y hy
      exact (show V ≤ U ⊔ V from le_sup_right) (hc hy)
  exact ⟨(f.comp B.val).codRestrict U (fun x => hb x.property),
    (f.comp C.val).codRestrict V (fun x => hc x.property),
    (f.comp (B ⊔ C : Subalgebra k K).val).codRestrict (U ⊔ V) (fun z => hs z.property),
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end
end Q484.Crystal
